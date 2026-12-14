// Starts the language server of the Sequent compiler for Melcore files, if
// the settings say where it is: melcore.server.path.
const path = require('path');
const { workspace, window } = require('vscode');
const { LanguageClient } = require('vscode-languageclient/node');

let client;

function activate() {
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

function deactivate() {
  return client ? client.stop() : undefined;
}

module.exports = { activate, deactivate };
