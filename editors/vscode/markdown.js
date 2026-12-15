// Melcore code blocks in the Markdown preview: tokens by the grammar that
// the editor uses, in the classes that the preview has colours for.
const fs = require('fs');
const path = require('path');

// A token has the class of the innermost of its scopes that begins so
const classes = [
  ['comment', 'hljs-comment'],
  ['string', 'hljs-string'],
  ['constant.numeric', 'hljs-number'],
  ['constant.language', 'hljs-literal'],
  ['keyword.operator.word', 'hljs-keyword'],
  ['keyword.operator', ''],
  ['keyword', 'hljs-keyword'],
  ['storage', 'hljs-keyword'],
  ['entity.name.function', 'hljs-title'],
  ['entity.name', 'hljs-type'],
  ['support.type', 'hljs-type'],
  ['support.function', 'hljs-built_in'],
];

function classOf(scopes) {
  for (let i = scopes.length - 1; i >= 0; i--) {
    const found = classes.find(([prefix]) => scopes[i].startsWith(prefix));
    if (found) return found[1];
  }
  return '';
}

function escaped(text) {
  return text.replace(/[&<>"]/g, (c) =>
    ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
}

// The function from Melcore code to its HTML
async function highlighter() {
  const vsctm = require('vscode-textmate');
  const oniguruma = require('vscode-oniguruma');
  const wasm = fs.readFileSync(path.join(
    path.dirname(require.resolve('vscode-oniguruma')), 'onig.wasm'));
  await oniguruma.loadWASM(
    wasm.buffer.slice(wasm.byteOffset, wasm.byteOffset + wasm.byteLength));
  const file = path.join(__dirname, 'syntaxes', 'melcore.tmLanguage.json');
  const registry = new vsctm.Registry({
    onigLib: Promise.resolve({
      createOnigScanner: (patterns) => new oniguruma.OnigScanner(patterns),
      createOnigString: (s) => new oniguruma.OnigString(s),
    }),
    loadGrammar: async () =>
      vsctm.parseRawGrammar(fs.readFileSync(file, 'utf8'), file),
  });
  const grammar = await registry.loadGrammar('source.melcore');
  return (code) => {
    let stack = vsctm.INITIAL;
    return code.split('\n').map((line) => {
      const result = grammar.tokenizeLine(line, stack);
      stack = result.ruleStack;
      return result.tokens.map((token) => {
        const text = escaped(line.slice(token.startIndex, token.endIndex));
        const name = classOf(token.scopes);
        if (name) return `<span class="${name}">${text}</span>`;
        // A class that the preview has no colour for: for a stylesheet
        return text.replace(/[(){}\[\]]/g,
          '<span class="melcore-bracket">$&</span>');
      }).join('');
    }).join('\n');
  };
}

// Every other language keeps the highlighter that the preview has
function extend(md, highlight) {
  const other = md.options.highlight;
  md.options.highlight = (code, language, attrs) =>
    /^melcore$/i.test(language || '') ? highlight(code)
      : other ? other(code, language, attrs) : '';
  return md;
}

module.exports = { highlighter, extend };
