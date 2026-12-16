module
public import Net.CertsLoader


@[expose] public section

namespace Net

set_option maxRecDepth 1000000 in
load_certificate 3 2

end Net
