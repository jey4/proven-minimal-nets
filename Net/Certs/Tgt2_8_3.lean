module
public import Net.CertsLoader

@[expose] public section

namespace Net
set_option maxRecDepth 1000000 in
load_certificate_task gt2 8 3
end Net
