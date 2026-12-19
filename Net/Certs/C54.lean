module
public import Net.CertsLoader


@[expose] public section

namespace Net

set_option maxRecDepth 1000000 in
load_certificate 5 4

end Net
