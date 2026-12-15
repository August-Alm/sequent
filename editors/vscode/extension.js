// Starts the language server of the Sequent compiler for Melcore files, if
// the settings say where it is: melcore.server.path. Gives the Markdown
// preview the colours of ```melcore blocks.
const path = require('path');
const { workspace, window } = require('vscode');
const { LanguageClient } = require('vscode-languageclient/node');
const markdown = require('./markdown');

let client;

function startServer() {
  const folder = workspace.workspaceFolders && workspace.workspaceFolders[0];
  const config = workspace.getConfiguration('melcore');
  const server = config.get('server.path');
  if (!server || !folder) return;
  const root = folder.uri.fsPath;
  client = new LanguageClient(
    'melcore',
    'Melcore',
    {
      command: path.isAbsolute(server) ? server : path.join(root, server),
      options: { cwd: root },
    },
    {
      documentSelector: [{ scheme: 'file', language: 'melcore' }],
      initializationOptions: { libraries: config.get('libraries') },
    },
  );
  client.start().catch((error) =>
    window.showErrorMessage(`Melcore language server: ${error.message}`));
}

async function activate() {
  startServer();
  const highlight = await markdown.highlighter().catch((error) => {
    console.error(`Melcore in Markdown: ${error.message}`);
  });
  return {
    extendMarkdownIt: (md) => (highlight ? markdown.extend(md, highlight) : md),
  };
}

function deactivate() {
  return client ? client.stop() : undefined;
}

module.exports = { activate, deactivate };
