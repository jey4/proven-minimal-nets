module
/- Certificate SHA-256: a010089c1eefaec9f53e304e45efab0c303957db73f7476350aac11cd23ce9d7
The shared LRAT database for `gt2_4_1`: db/tab/emptyKey are defined via
a meta command and force-exported, so every importing module kernel-reduces
against the same constants instead of re-embedding the rows. -/
public import Net.CertsLoader

@[expose] public section

namespace Net
set_option maxRecDepth 1000000 in
load_certificate_data_task gt2 4 1
end Net
