import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P515L1654S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1654 1 0,.corner [1,72057594037927936,7,9,0,2,1,8,5,12,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,-1224693029996444]⟩
def localLedger : Ledger := fun key => if key = (515,1654,1,0) then some [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1224693029996444),(-5439393586742557,-4079545190056918),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P515L1654S1O0
namespace FifthStrict.CloudRoute.Crop.P515L1654S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1654 2 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-953909238513195]⟩
def localLedger : Ledger := fun key => if key = (515,1654,2,0) then some [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-953909238513195),(-4079545190056918,-2719696793371279),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P515L1654S2O0
namespace FifthStrict.CloudRoute.Crop.P515L1654S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1654 6 0,.corner [1,72057594037927936,7,0,6,2,1,8,5,12,1,3,0] [0]],[0,1,-7,-667415450377798]⟩
def localLedger : Ledger := fun key => if key = (515,1654,6,0) then some [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-667415450377798),(-2719696793371279,-1359848396685640),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P515L1654S6O0
namespace FifthStrict.CloudRoute.Crop.P515L1654S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1654 7 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-562599032938347]⟩
def localLedger : Ledger := fun key => if key = (515,1654,7,0) then some [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-562599032938347),(-2719696793371279,-1359848396685640),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P515L1654S7O0
namespace FifthStrict.CloudRoute.Crop.P515L1654S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-1359848396685640,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1654 8 0,.corner [1,72057594037927936,7,0,2,10,1,11,8,5,2,1,4,1,1,10,1,0,0] [0]],[0,1,-7,-562599032938347]⟩
def localLedger : Ledger := fun key => if key = (515,1654,8,0) then some [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-562599032938347),(-1359848396685640,0),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P515L1654S8O0
namespace FifthStrict.CloudRoute.Crop.P515L1654S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,9,0,6,2,7,1,3,4,12,2,2,6,1,1,2,1,0,2,2,5,1,1,9,1,0,0] [0],.land 515 1654 9 0],[0,1,-7,-4035589877549797]⟩
def localLedger : Ledger := fun key => if key = (515,1654,9,0) then some [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4035589877549797,-2152720621883098),(-5439393586742557,-4079545190056918),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P515L1654S9O0
namespace FifthStrict.CloudRoute.Crop.P515L1654S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1654 11 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-1060882339742201]⟩
def localLedger : Ledger := fun key => if key = (515,1654,11,0) then some [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1060882339742201),(-4079545190056918,-2719696793371279),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P515L1654S11O0
namespace FifthStrict.CloudRoute.Crop.P515L1654S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,6,2,7,1,11,3,4,12,1,3,0] [0],.land 515 1654 14 0],[0,1,-7,-4060969282745895]⟩
def localLedger : Ledger := fun key => if key = (515,1654,14,0) then some [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-4060969282745895,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P515L1654S14O0
namespace FifthStrict.CloudRoute.Crop.P515L1654S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,1,11,4,12,1,3,0] [0],.land 515 1654 15 0],[0,1,-7,-4060969282745895]⟩
def localLedger : Ledger := fun key => if key = (515,1654,15,0) then some [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-4060969282745895,-2152720621883098),(-1359848396685640,0),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P515L1654S15O0
namespace FifthStrict.CloudRoute.Crop.P515L1654S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1654 18 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-653655332220315]⟩
def localLedger : Ledger := fun key => if key = (515,1654,18,0) then some [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-653655332220315),(-2719696793371279,-1359848396685640),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P515L1654S18O0
namespace FifthStrict.CloudRoute.Crop.P515L1654S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1654 19 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-1316107455520780]⟩
def localLedger : Ledger := fun key => if key = (515,1654,19,0) then some [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1316107455520780),(-2719696793371279,-1359848396685640),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P515L1654S19O0
namespace FifthStrict.CloudRoute.Crop.P515L1655S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,1,3,4,12,1,3,0] [0],.land 515 1655 5 0],[0,1,-7,-4251166022784947]⟩
def localLedger : Ledger := fun key => if key = (515,1655,5,0) then some [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-4251166022784947,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P515L1655S5O0
namespace FifthStrict.CloudRoute.Crop.P515L1655S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1655 6 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,1,1,0] [0]],[0,1,-7,-877413617258471]⟩
def localLedger : Ledger := fun key => if key = (515,1655,6,0) then some [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-877413617258471),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P515L1655S6O0
namespace FifthStrict.CloudRoute.Crop.P515L1655S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1655 11 0,.corner [1,72057594037927936,7,0,2,10,1,8,5,12,1,4,0] [0]],[0,1,-7,-220426341889842]⟩
def localLedger : Ledger := fun key => if key = (515,1655,11,0) then some [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-220426341889842),(-2719696793371279,0),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P515L1655S11O0
namespace FifthStrict.CloudRoute.Crop.P515L1655S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1655 12 0,.corner [1,72057594037927936,7,0,2,10,1,8,5,12,1,4,0] [0]],[0,1,-7,-649805294970868]⟩
def localLedger : Ledger := fun key => if key = (515,1655,12,0) then some [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,-649805294970868),(-2719696793371279,0),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P515L1655S12O0
namespace FifthStrict.CloudRoute.Crop.P515L1655S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 515 1655 13 0,.corner [1,72057594037927936,7,0,2,10,1,8,5,12,1,4,0] [0]],[0,1,-7,-951918287189927]⟩
def localLedger : Ledger := fun key => if key = (515,1655,13,0) then some [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-951918287189927),(-2719696793371279,0),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P515L1655S13O0
