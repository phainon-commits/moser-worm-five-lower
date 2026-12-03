import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L29581S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12578597669342164),(-8341792409797002,-8207247370929309),(-11558711371827934,-11218749272656524),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 29581 9 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,12,0] [0]],[0,1,-9,-1121662920313193]⟩
def localLedger : Ledger := fun key => if key = (768,29581,9,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12578597669342164),(-8341792409797002,-8207247370929309),(-11558711371827934,-11218749272656524),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1121662920313193)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L29581S9O0
namespace FifthStrict.CloudRoute.Crop.P768L29581S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12578597669342164),(-8476337448664696,-8341792409797002),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 29581 10 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,12,0] [0]],[0,1,-9,-1194665189408959]⟩
def localLedger : Ledger := fun key => if key = (768,29581,10,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12578597669342164),(-8476337448664696,-8341792409797002),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1194665189408959)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L29581S10O0
namespace FifthStrict.CloudRoute.Crop.P768L29581S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12578597669342164),(-8476337448664696,-8341792409797002),(-11558711371827934,-11218749272656524),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 29581 11 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,12,0] [0]],[0,1,-9,-1177688420253623]⟩
def localLedger : Ledger := fun key => if key = (768,29581,11,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12578597669342164),(-8476337448664696,-8341792409797002),(-11558711371827934,-11218749272656524),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1177688420253623)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L29581S11O0
namespace FifthStrict.CloudRoute.Crop.P768L29581S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12578597669342164),(-8610882487532389,-8476337448664696),(-11558711371827934,-11218749272656524),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 29581 12 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,12,0] [0]],[0,1,-9,-1234474127811152]⟩
def localLedger : Ledger := fun key => if key = (768,29581,12,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12918559768513574,-12578597669342164),(-8610882487532389,-8476337448664696),(-11558711371827934,-11218749272656524),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1234474127811152)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L29581S12O0
namespace FifthStrict.CloudRoute.Crop.P768L29583S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-11218749272656524),(-10225422953944712,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 29583 12 0,.corner [1,72057594037927936,8,0,6,2,7,10,1,11,12,0] [0]],[0,1,-9,-1167337346870074]⟩
def localLedger : Ledger := fun key => if key = (768,29583,12,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-11218749272656524),(-10225422953944712,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1167337346870074)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L29583S12O0
namespace FifthStrict.CloudRoute.Crop.P768L29584S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-8610882487532389,-8072702332061615),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 29584 12 0,.corner [1,72057594037927936,8,0,6,2,7,10,1,11,12,0] [0]],[0,1,-9,-1103193838385332]⟩
def localLedger : Ledger := fun key => if key = (768,29584,12,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-8610882487532389,-8072702332061615),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1103193838385332)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L29584S12O0
namespace FifthStrict.CloudRoute.Crop.P768L29590S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71626657239287959,71921417145622478),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 29590 0 0,.corner [1,72057594037927936,7,0,9,6,2,1,11,12,1,3,0] [0]],[0,1,-9,-1120163401781264]⟩
def localLedger : Ledger := fun key => if key = (768,29590,0,0) then some [(71626657239287959,71921417145622478),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1120163401781264)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L29590S0O0
namespace FifthStrict.CloudRoute.Crop.P768L29590S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71626657239287959,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9956332876209325),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 29590 3 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,12,2,0,4,1,1,9,1,0,0] [0]],[0,1,-9,-1092285759799870]⟩
def localLedger : Ledger := fun key => if key = (768,29590,3,0) then some [(71626657239287959,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9956332876209325),(-4079545190056918,-2719696793371279),(-2152720621883098,-1092285759799870)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L29590S3O0
namespace FifthStrict.CloudRoute.Crop.P768L29595S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-11898673470999344,-11728692421413639),(-8610882487532389,-8072702332061615),(-13088540818099279,-12918559768513574),(-10225422953944712,-9687242798473938),(-4759469388399738,-4079545190056918),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,6,2,1,12,0] [0],.corner [3,32408496716648704,5,0,6,2,1,4,0,21642603618227712,6,2,1,5,4,0,6,0,18006493703051520,6,2,1,3,4,0,6,0] [0],.corner [1,72057594037927936,7,0,9,6,2,1,4,12,0] [0],.corner [1,72057594037927936,7,0,9,6,2,1,11,12,0] [0],.corner [3,25795046382654208,6,2,1,5,4,0,6,0,39067982981782016,6,2,1,3,4,0,6,0,7194564673491712,6,0,9,6,2,1,12,0] [0]],[0,1,1,2,3,-9,-1614540466412324,-2,345311230270888240,-6,-13003550293306427,4,-1,72510936958291515,-3,4421398595017775]⟩
def localLedger : Ledger := fun key => none
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L29595S0O0
namespace FifthStrict.CloudRoute.Crop.P768L29595S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 29595 1 0,.corner [1,72057594037927936,7,0,9,6,2,1,11,12,1,3,0] [0]],[0,1,-9,-1140186045436583]⟩
def localLedger : Ledger := fun key => if key = (768,29595,1,0) then some [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1140186045436583)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L29595S1O0
namespace FifthStrict.CloudRoute.Crop.P768L29595S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,10,1,3,4,0] [0],.land 768 29595 3 0],[0,1,-9,-3189347654896192]⟩
def localLedger : Ledger := fun key => if key = (768,29595,3,0) then some [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3189347654896192,-2152720621883098)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L29595S3O0
namespace FifthStrict.CloudRoute.Crop.P768L29595S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 29595 5 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0]],[0,1,-9,-1120130975863947]⟩
def localLedger : Ledger := fun key => if key = (768,29595,5,0) then some [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1120130975863947)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L29595S5O0
namespace FifthStrict.CloudRoute.Crop.P768L29602S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71331897332953441,71921417145622478),(345753370130390018,345974440060140906),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12578597669342164,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 29602 0 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,12,1,6,0] [0]],[0,1,-9,-1159577464568130]⟩
def localLedger : Ledger := fun key => if key = (768,29602,0,0) then some [(71331897332953441,71921417145622478),(345753370130390018,345974440060140906),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12578597669342164,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1159577464568130)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L29602S0O0
namespace FifthStrict.CloudRoute.Crop.P768L29604S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-5439393586742557,-4759469388399738),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,2,7,1,5,12,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L29604S2O0
namespace FifthStrict.CloudRoute.Crop.P768L29604S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4759469388399738,-4079545190056918),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 29604 3 0,.corner [1,72057594037927936,7,0,9,6,2,1,11,12,0] [0]],[0,1,-9,-1377552407108802]⟩
def localLedger : Ledger := fun key => if key = (768,29604,3,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4759469388399738,-4079545190056918),(-2152720621883098,-1377552407108802)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L29604S3O0
namespace FifthStrict.CloudRoute.Crop.P768L29604S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 29604 4 0,.corner [1,72057594037927936,7,0,9,6,2,1,11,12,0] [0]],[0,1,-9,-1115195751248289]⟩
def localLedger : Ledger := fun key => if key = (768,29604,4,0) then some [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-2152720621883098,-1115195751248289)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P768L29604S4O0
