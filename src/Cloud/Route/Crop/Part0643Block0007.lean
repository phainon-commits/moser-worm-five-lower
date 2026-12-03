import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P643L3804S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3804 5 0,.corner [1,72057594037927936,6,0,6,2,1,10,11,0] [0],.corner [1,72057594037927936,7,0,6,2,1,5,10,11,1,1,0] [0]],[0,1,-9,3546501119745182,2,-7,-3142358177248118]⟩
def localLedger : Ledger := fun key => if key = (643,3804,5,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-3142358177248118),(-5439393586742557,-2719696793371279),(2152720621883097,3546501119745182)] else (none)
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
end FifthStrict.CloudRoute.Crop.P643L3804S5O0
namespace FifthStrict.CloudRoute.Crop.P643L3804S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3804 6 0,.corner [1,72057594037927936,7,0,6,2,1,9,10,11,0] [0],.corner [1,72057594037927936,8,0,6,2,1,8,5,10,11,0] [0]],[0,1,-9,4114621205538715,2,-7,-2702548166854162]⟩
def localLedger : Ledger := fun key => if key = (643,3804,6,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2702548166854162),(-5439393586742557,-2719696793371279),(2152720621883097,4114621205538715)] else (none)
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
end FifthStrict.CloudRoute.Crop.P643L3804S6O0
namespace FifthStrict.CloudRoute.Crop.P643L3804S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3804 7 0,.corner [1,72057594037927936,8,0,6,2,1,9,5,10,11,1,2,0] [0]],[0,1,-7,-2878654764955036]⟩
def localLedger : Ledger := fun key => if key = (643,3804,7,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-2878654764955036),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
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
end FifthStrict.CloudRoute.Crop.P643L3804S7O0
namespace FifthStrict.CloudRoute.Crop.P643L3804S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3804 8 0,.corner [1,72057594037927936,8,0,6,2,1,9,5,10,11,1,1,0] [0]],[0,1,-7,-2462300942572306]⟩
def localLedger : Ledger := fun key => if key = (643,3804,8,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2462300942572306),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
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
end FifthStrict.CloudRoute.Crop.P643L3804S8O0
namespace FifthStrict.CloudRoute.Crop.P643L3805S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335584153361849134,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2287265660750792,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 643 3805 0 0,.corner [1,72057594037927936,8,0,6,2,12,1,5,10,11,1,1,0] [0]],[0,1,-7,-3061441822599167]⟩
def localLedger : Ledger := fun key => if key = (643,3805,0,0) then some [(61310060517579817,66026219018932111),(335584153361849134,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2287265660750792,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-3061441822599167),(-4079545190056918,-2719696793371279),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P643L3805S0O0
namespace FifthStrict.CloudRoute.Crop.P643L3805S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335584153361849134,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2287265660750792,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 643 3805 1 0,.corner [1,72057594037927936,5,11,6,2,1,5,0] [0]],[0,1,-7,-3436398557207108]⟩
def localLedger : Ledger := fun key => if key = (643,3805,1,0) then some [(61310060517579817,66026219018932111),(335584153361849134,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2287265660750792,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-3436398557207108),(-5439393586742557,-4079545190056918),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P643L3805S1O0
namespace FifthStrict.CloudRoute.Crop.P643L3805S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 643 3805 2 0,.corner [1,72057594037927936,9,0,6,2,12,1,8,5,10,11,2,1,5,1,1,2,1,0,2,2,5,1,1,11,1,0,0] [0]],[0,1,-7,-2461382928824263]⟩
def localLedger : Ledger := fun key => if key = (643,3805,2,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2461382928824263),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P643L3805S2O0
namespace FifthStrict.CloudRoute.Crop.P643L3805S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,5,0,6,2,7,1,0] [0],.land 643 3805 3 0,.corner [1,72057594037927936,6,0,6,2,1,10,11,0] [0],.corner [1,72057594037927936,7,0,6,2,1,5,10,11,1,1,0] [0]],[0,1,2,-9,3071364873874131,3,-7,-3617494423119169,-5,-2514921000618504]⟩
def localLedger : Ledger := fun key => if key = (643,3805,3,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-12238635570170754,-11558711371827934),(-2514921000618504,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-3617494423119169),(-5439393586742557,-2719696793371279),(2152720621883097,3071364873874131)] else (none)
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
end FifthStrict.CloudRoute.Crop.P643L3805S3O0
namespace FifthStrict.CloudRoute.Crop.P643L3805S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3805 4 0,.corner [1,72057594037927936,7,0,6,2,1,9,10,11,0] [0],.corner [1,72057594037927936,7,0,6,2,1,5,10,11,0] [0]],[0,1,-9,3631470714058766,2,-7,-3219356039933286]⟩
def localLedger : Ledger := fun key => if key = (643,3805,4,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-3219356039933286),(-5439393586742557,-2719696793371279),(2152720621883097,3631470714058766)] else (none)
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
end FifthStrict.CloudRoute.Crop.P643L3805S4O0
namespace FifthStrict.CloudRoute.Crop.P643L3805S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3805 5 0,.corner [1,72057594037927936,7,0,6,2,1,9,10,11,0] [0],.corner [1,72057594037927936,8,0,6,2,1,9,5,10,11,1,2,0] [0]],[0,1,-9,4067906267323927,2,-7,-3394055353222600]⟩
def localLedger : Ledger := fun key => if key = (643,3805,5,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-3394055353222600),(-5439393586742557,-2719696793371279),(2152720621883097,4067906267323927)] else (none)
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
end FifthStrict.CloudRoute.Crop.P643L3805S5O0
namespace FifthStrict.CloudRoute.Crop.P643L3805S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3805 6 0,.corner [1,72057594037927936,8,0,6,2,1,9,5,10,11,1,1,0] [0]],[0,1,-7,-2970386243893140]⟩
def localLedger : Ledger := fun key => if key = (643,3805,6,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2970386243893140),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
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
end FifthStrict.CloudRoute.Crop.P643L3805S6O0
namespace FifthStrict.CloudRoute.Crop.P643L3805S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 643 3805 8 0,.corner [1,72057594037927936,7,0,6,2,12,1,8,5,0] [0]],[0,1,-7,-2206657892748307]⟩
def localLedger : Ledger := fun key => if key = (643,3805,8,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2206657892748307),(-1359848396685640,0),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P643L3805S8O0
namespace FifthStrict.CloudRoute.Crop.P643L3805S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3805 9 0,.corner [1,72057594037927936,7,0,6,2,1,9,10,11,0] [0],.corner [1,72057594037927936,9,0,6,2,12,1,8,5,10,11,2,0,4,1,1,6,1,0,2,1,4,1,1,5,1,0,0] [0]],[0,1,-9,4197539320150040,2,-7,-2437136269006440]⟩
def localLedger : Ledger := fun key => if key = (643,3805,9,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2437136269006440),(-2719696793371279,-1359848396685640),(2152720621883097,4197539320150040)] else (none)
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
end FifthStrict.CloudRoute.Crop.P643L3805S9O0
namespace FifthStrict.CloudRoute.Crop.P643L3805S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3805 10 0,.corner [1,72057594037927936,7,0,6,2,1,9,10,11,1,1,0] [0]],[0,1,-9,4277387781255349]⟩
def localLedger : Ledger := fun key => if key = (643,3805,10,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(2152720621883097,4277387781255349)] else (none)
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
end FifthStrict.CloudRoute.Crop.P643L3805S10O0
namespace FifthStrict.CloudRoute.Crop.P643L3805S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 643 3805 11 0,.corner [1,72057594037927936,8,0,6,2,1,9,5,10,11,2,0,4,1,1,6,1,0,0] [0]],[0,1,-7,-2331339868288074]⟩
def localLedger : Ledger := fun key => if key = (643,3805,11,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2331339868288074),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)] else (none)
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
end FifthStrict.CloudRoute.Crop.P643L3805S11O0
namespace FifthStrict.CloudRoute.Crop.P643L3805S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 643 3805 18 0,.corner [1,72057594037927936,8,0,6,2,12,1,8,5,4,1,3,0] [0]],[0,1,-7,-2427727708952908]⟩
def localLedger : Ledger := fun key => if key = (643,3805,18,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,-2427727708952908),(-2719696793371279,0),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P643L3805S18O0
