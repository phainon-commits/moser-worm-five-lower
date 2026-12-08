import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P609L1899S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,69563337894946331),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8499052479285243,8839014578456653),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,2,1,11,3,5,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,9,0,9,6,2,7,1,11,3,4,2,0,4,1,1,9,1,0,2,0,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,9,6,2,1,3,5,1,4,0] [0],.land 609 1899 2 0,.corner [1,72057594037927936,7,0,9,2,1,11,3,5,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,3,-9,-1578815752440199,4,-7,-6445525845958800,-7,-8160197545046228,-6,16911196744761]⟩
def localLedger : Ledger := fun key => if key = (609,1899,2,0) then some [(68384298269608258,69563337894946331),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8499052479285243,8839014578456653),(-4305441243766195,-3767261088295421),(16911196744761,2719696793371278),(-8160197545046228,-6445525845958800),(-2719696793371279,0),(-1578815752440199,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1899S2O0
namespace FifthStrict.CloudRoute.Crop.P609L1899S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,69563337894946331),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,8499052479285243),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,6,2,7,1,11,3,4,2,0,4,1,1,9,1,0,2,0,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,9,6,2,1,3,5,1,4,0] [0],.land 609 1899 3 0,.corner [1,72057594037927936,7,0,9,2,1,11,3,5,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,-9,-1641134762643901,3,-7,-6381442145277109,-7,-8308871817096864]⟩
def localLedger : Ledger := fun key => if key = (609,1899,3,0) then some [(68384298269608258,69563337894946331),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,8499052479285243),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8308871817096864,-6381442145277109),(-2719696793371279,0),(-1641134762643901,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1899S3O0
namespace FifthStrict.CloudRoute.Crop.P609L1899S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,3,5,0] [0],.land 609 1899 4 0,.corner [1,72057594037927936,6,0,9,2,1,3,5,0] [0]],[0,1,-9,-3293480245768223,2,-7,-5390514758978808]⟩
def localLedger : Ledger := fun key => if key = (609,1899,4,0) then some [(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-5390514758978808),(-2719696793371279,0),(-3293480245768223,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1899S4O0
namespace FifthStrict.CloudRoute.Crop.P609L1900S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(9178976677628063,9518938776799473),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,2,1,3,5,12,1,4,0] [0],.corner [1,72057594037927936,6,0,9,2,1,3,5,0] [0],.corner [1,72057594037927936,7,0,9,2,1,11,3,5,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,9,6,2,1,3,5,1,4,0] [0]],[0,1,-7,-6458161865649292,2,-3,10611356628042660,3,-2,328952055469322472]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P609L1900S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1900S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8839014578456653,9178976677628063),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,2,1,3,5,12,1,4,0] [0],.corner [1,72057594037927936,6,0,9,2,1,3,5,0] [0],.corner [1,72057594037927936,7,0,9,2,1,11,3,5,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,9,6,2,1,3,5,1,4,0] [0]],[0,1,-7,-6458161865649292,2,-3,10611356628042660,3,-2,328952055469322472]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P609L1900S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1900S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,3,5,0] [0],.land 609 1900 2 0,.corner [1,72057594037927936,6,0,9,2,1,3,5,0] [0]],[0,1,-9,-3148645922903869,2,-7,-5526040681845343]⟩
def localLedger : Ledger := fun key => if key = (609,1900,2,0) then some [(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-5526040681845343),(-2719696793371279,0),(-3148645922903869,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1900S2O0
namespace FifthStrict.CloudRoute.Crop.P609L1906S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,7,1,3,4,2,2,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,0,9,7,10,1,3,4,0] [0],.land 609 1906 0 0,.corner [1,72057594037927936,6,0,9,7,1,3,4,0] [0],.corner [1,72057594037927936,9,0,9,6,7,8,1,3,4,12,2,2,6,1,1,7,1,0,2,2,5,1,1,0,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,7,1,3,4,12,2,2,6,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,0,9,7,8,1,3,4,1,5,0] [0],.corner [1,72057594037927936,7,0,9,2,7,1,3,4,1,4,0] [0],.corner [1,72057594037927936,7,0,9,6,7,1,3,4,0] [6,0,0],.corner [1,72057594037927936,8,0,9,6,7,1,3,4,12,2,2,6,1,1,7,1,0,0] [6,0,0],.corner [1,72057594037927936,7,0,9,6,7,1,3,4,1,4,0] [0]],[0,1,2,-9,-6103988702889711,-7,-12694375533022659,3,4,5,-7,-12916323731298583,-9,-4305441243766195,3,6,7,-7,-12916323731298583,-9,-4305441243766195,-3,7074237752028440,8,9,-9,-4305441243766195,3,10,7,-7,-12916323731298583,-9,-4305441243766195,-3,7074237752028440,-2,318340698841279812,-6,9584308525390757]⟩
def localLedger : Ledger := fun key => if key = (609,1906,0,0) then some [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,9584308525390757),(-12694375533022659,-8610882487532389),(-5439393586742557,0),(-6103988702889711,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1906S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1906S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 1906 1 0,.corner [1,72057594037927936,6,9,2,1,3,5,0,2,1,4,1,1,1,1,0,0] [0]],[0,1,-7,-3886445069410093]⟩
def localLedger : Ledger := fun key => if key = (609,1906,1,0) then some [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-3886445069410093),(-10878787173485114,0),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1906S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1906S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,38006868778953472,6,2,1,3,5,0,9,0,34050725258974464,5,2,1,3,4,0,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P609L1906S2O0
namespace FifthStrict.CloudRoute.Crop.P609L1906S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 1906 3 0,.corner [1,72057594037927936,7,9,2,1,3,8,5,0,2,1,5,1,1,1,1,0,0] [0]],[0,1,-7,-1715851281901828]⟩
def localLedger : Ledger := fun key => if key = (609,1906,3,0) then some [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,0),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1906S3O0
namespace FifthStrict.CloudRoute.Crop.P609L1906S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,8841369316224512,6,2,1,3,5,0,9,0,63216224721703424,5,2,1,3,4,0,0] [0],.corner [1,72057594037927936,5,2,1,3,4,0,0] [0],.corner [1,72057594037927936,6,9,2,1,3,5,0,1,1,0] [0],.corner [1,72057594037927936,7,0,9,2,1,3,4,5,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,1,3,8,5,1,2,0] [0],.corner [1,72057594037927936,7,0,9,2,7,1,3,5,0] [0],.corner [1,72057594037927936,8,0,9,2,7,1,3,11,5,2,0,4,1,1,9,1,0,0] [0]],[0,1,2,3,4,-7,-4305441243766195,5,-6,5439393586742556,1,-4,10198862975142293,-8,-5439393586742557,-1,68384298269608258,1,-5,-3229080932824647,6,-3,21222713256085320,-2,332489174345336692]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P609L1906S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0609Block0004 : List (Ledger × CropRoute.Packet × Box) := [(P609L1899S2O0.localLedger,P609L1899S2O0.packet,P609L1899S2O0.box),(P609L1899S3O0.localLedger,P609L1899S3O0.packet,P609L1899S3O0.box),(P609L1899S4O0.localLedger,P609L1899S4O0.packet,P609L1899S4O0.box),(P609L1900S0O0.localLedger,P609L1900S0O0.packet,P609L1900S0O0.box),(P609L1900S1O0.localLedger,P609L1900S1O0.packet,P609L1900S1O0.box),(P609L1900S2O0.localLedger,P609L1900S2O0.packet,P609L1900S2O0.box),(P609L1906S0O0.localLedger,P609L1906S0O0.packet,P609L1906S0O0.box),(P609L1906S1O0.localLedger,P609L1906S1O0.packet,P609L1906S1O0.box),(P609L1906S2O0.localLedger,P609L1906S2O0.packet,P609L1906S2O0.box),(P609L1906S3O0.localLedger,P609L1906S3O0.packet,P609L1906S3O0.box),(P609L1906S4O0.localLedger,P609L1906S4O0.packet,P609L1906S4O0.box)]
private theorem batchOK_Part0609Block0004 : CropRoute.batchPackets batchRows_Part0609Block0004 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P609L1899S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0004 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0004 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1899S2O0
namespace FifthStrict.CloudRoute.Crop.P609L1899S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0004 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0004 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1899S3O0
namespace FifthStrict.CloudRoute.Crop.P609L1899S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0004 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0004 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1899S4O0
namespace FifthStrict.CloudRoute.Crop.P609L1900S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0004 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0004 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1900S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1900S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0004 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0004 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1900S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1900S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0004 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0004 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1900S2O0
namespace FifthStrict.CloudRoute.Crop.P609L1906S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0004 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0004 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1906S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1906S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0004 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0004 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1906S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1906S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0004 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0004 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1906S2O0
namespace FifthStrict.CloudRoute.Crop.P609L1906S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0004 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0004 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1906S3O0
namespace FifthStrict.CloudRoute.Crop.P609L1906S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0004 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0004 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1906S4O0
