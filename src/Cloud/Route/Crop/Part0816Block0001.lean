import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P816L2260S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(72805696864626033,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 816 2260 0 0,.corner [1,72057594037927936,6,0,6,2,7,1,12,1,3,0] [0],.corner [2,49647930112456448,6,2,7,1,8,4,0,0,22409663925471488,5,0,2,7,1,4,0] [0]],[0,1,-9,-2257104693758320,2,-5,-8902224310594657]⟩
def localLedger : Ledger := fun key => if key = (816,2260,0,0) then some [(72805696864626033,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-339962099171410,0),(-9687242798473938,-8902224310594657),(2719696793371278,3059658892542687),(-11839963420357035,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2257104693758320)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2260S0O0
namespace FifthStrict.CloudRoute.Crop.P816L2368S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 816 2368 2 0,.corner [1,72057594037927936,6,0,2,7,1,8,12,0] [0]],[0,1,-7,-9174426916104513]⟩
def localLedger : Ledger := fun key => if key = (816,2368,2,0) then some [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-10763603109415486,-9174426916104513),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2368S2O0
namespace FifthStrict.CloudRoute.Crop.P816L2368S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 816 2368 3 0,.corner [1,72057594037927936,7,0,2,7,10,1,8,12,0] [0]],[0,1,-7,-9045247105544898]⟩
def localLedger : Ledger := fun key => if key = (816,2368,3,0) then some [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-10763603109415486,-9045247105544898),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2368S3O0
namespace FifthStrict.CloudRoute.Crop.P816L2408S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-2719696793371279,0),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,69788890355273728,5,0,2,1,3,4,0,2268703682654208,6,0,2,7,1,3,4,0] [0],.land 816 2408 1 0],[0,1,-7,-8296369824531283]⟩
def localLedger : Ledger := fun key => if key = (816,2408,1,0) then some [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-2719696793371279,0),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-8296369824531283,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2408S1O0
namespace FifthStrict.CloudRoute.Crop.P816L2426S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(353711887601422013,357249006477436233),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 816 2426 0 0,.corner [2,10098295947718656,6,1,8,4,0,2,7,2,1,4,1,1,4,1,0,0,61959298090209280,6,8,0,6,2,7,1,2,1,4,1,1,6,1,0,0] [0]],[0,1,-7,-4854889045216679]⟩
def localLedger : Ledger := fun key => if key = (816,2426,0,0) then some [(70742377520284405,75458536021636699),(353711887601422013,357249006477436233),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4854889045216679),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2426S0O0
namespace FifthStrict.CloudRoute.Crop.P816L2426S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 816 2426 1 0,.corner [2,10098295947718656,6,1,8,4,0,2,7,2,1,4,1,1,4,1,0,0,61959298090209280,6,8,0,6,2,7,1,2,1,4,1,1,6,1,0,0] [0]],[0,1,-7,-4627855742529498]⟩
def localLedger : Ledger := fun key => if key = (816,2426,1,0) then some [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4627855742529498),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2426S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0816Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P816L2260S0O0.localLedger,P816L2260S0O0.packet,P816L2260S0O0.box),(P816L2368S2O0.localLedger,P816L2368S2O0.packet,P816L2368S2O0.box),(P816L2368S3O0.localLedger,P816L2368S3O0.packet,P816L2368S3O0.box),(P816L2408S1O0.localLedger,P816L2408S1O0.packet,P816L2408S1O0.box),(P816L2426S0O0.localLedger,P816L2426S0O0.packet,P816L2426S0O0.box),(P816L2426S1O0.localLedger,P816L2426S1O0.packet,P816L2426S1O0.box)]
private theorem batchOK_Part0816Block0001 : CropRoute.batchPackets batchRows_Part0816Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P816L2260S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2260S0O0
namespace FifthStrict.CloudRoute.Crop.P816L2368S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2368S2O0
namespace FifthStrict.CloudRoute.Crop.P816L2368S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2368S3O0
namespace FifthStrict.CloudRoute.Crop.P816L2408S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2408S1O0
namespace FifthStrict.CloudRoute.Crop.P816L2426S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2426S0O0
namespace FifthStrict.CloudRoute.Crop.P816L2426S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2426S1O0
