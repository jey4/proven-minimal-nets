module
/- Certificate SHA-256: 139a5c7e1c1074694634eb9e646310caf2cc3aa51abda2acbebece92ae035b5c
The shared LRAT database for `gt2_8_3`: db/tab/emptyKey are defined via
a meta command and force-exported, so every importing module kernel-reduces
against the same constants instead of re-embedding the rows. -/
public import Net.CertsLoader

@[expose] public section

namespace Net
set_option maxRecDepth 1000000 in
load_certificate_data_task gt2 8 3
end Net
