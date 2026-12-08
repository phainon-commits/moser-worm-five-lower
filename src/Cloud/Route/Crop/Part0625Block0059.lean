import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P625L9610S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-4036351166030808),(0,1359848396685639),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,6,2,7,10,1,3,4,12,1,1,0] [0],.land 625 9610 0 0],[0,1,-7,-7981583342672834]⟩
def localLedger : Ledger := fun key => if key = (625,9610,0,0) then some [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-4036351166030808),(0,1359848396685639),(-7981583342672834,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9610S0O0
namespace FifthStrict.CloudRoute.Crop.P625L9616S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-4036351166030808),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 9616 0 0,.corner [1,72057594037927936,6,0,2,10,1,3,5,0] [0]],[0,1,-7,-4673326966671192]⟩
def localLedger : Ledger := fun key => if key = (625,9616,0,0) then some [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-4036351166030808),(0,1359848396685639),(-6458161865649292,-4673326966671192),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9616S0O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 9629 0 0,.corner [1,72057594037927936,6,0,2,10,1,11,5,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,-4726641659923915]⟩
def localLedger : Ledger := fun key => if key = (625,9629,0,0) then some [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4726641659923915),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9629S0O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,7,10,1,5,1,5,0] [0],.corner [1,72057594037927936,7,0,2,7,10,11,1,5,0] [0],.corner [1,72057594037927936,7,0,9,2,7,10,1,4,1,6,0] [0],.corner [1,72057594037927936,6,0,9,2,10,1,5,1,3,0] [0]],[0,1,2,3,-7,-6458161865649292,-3,3537118876014220,-2,314803579965265592]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P625L9629S1O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 9629 3 0,.corner [1,72057594037927936,5,0,2,10,1,5,0] [0]],[0,1,-7,-4726678409296874]⟩
def localLedger : Ledger := fun key => if key = (625,9629,3,0) then some [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4726678409296874),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9629S3O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 625 9629 4 0,.corner [1,72057594037927936,6,0,9,2,10,1,5,1,5,0] [0]],[0,1,-7,-4805561298642075]⟩
def localLedger : Ledger := fun key => if key = (625,9629,4,0) then some [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4805561298642075),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9629S4O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,7,10,1,4,0] [0],.land 625 9629 7 0],[0,1,-7,-7845645250368402]⟩
def localLedger : Ledger := fun key => if key = (625,9629,7,0) then some [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-7845645250368402,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9629S7O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,7,10,1,4,1,6,0] [0],.land 625 9629 9 0],[0,1,-7,-7627601853113393]⟩
def localLedger : Ledger := fun key => if key = (625,9629,9,0) then some [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-7627601853113393,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9629S9O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 9629 11 0,.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0]],[0,1,-7,-1618631896601796]⟩
def localLedger : Ledger := fun key => if key = (625,9629,11,0) then some [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-1618631896601796),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9629S11O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 9629 12 0,.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0]],[0,1,-7,-1458148105464284]⟩
def localLedger : Ledger := fun key => if key = (625,9629,12,0) then some [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1458148105464284),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9629S12O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 9629 13 0,.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0]],[0,1,-7,-587546092570218]⟩
def localLedger : Ledger := fun key => if key = (625,9629,13,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-587546092570218),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9629S13O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 9629 14 0,.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0]],[0,1,-7,-1373019263867876]⟩
def localLedger : Ledger := fun key => if key = (625,9629,14,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9629S14O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 9629 15 0,.corner [1,72057594037927936,8,0,9,2,10,1,11,8,5,2,2,6,1,1,10,1,0,0] [0]],[0,1,-7,-587553298329622]⟩
def localLedger : Ledger := fun key => if key = (625,9629,15,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-587553298329622),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9629S15O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 9629 16 0,.corner [1,72057594037927936,8,0,9,2,10,1,11,8,5,2,2,6,1,1,10,1,0,0] [0]],[0,1,-7,-1373022146171638]⟩
def localLedger : Ledger := fun key => if key = (625,9629,16,0) then some [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373022146171638),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9629S16O0
namespace FifthStrict.CloudRoute.Crop.P625L9645S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 9645 0 0,.corner [1,72057594037927936,6,0,2,10,1,11,5,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,-5239294692130813]⟩
def localLedger : Ledger := fun key => if key = (625,9645,0,0) then some [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-8610882487532389,-5239294692130813),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9645S0O0
namespace FifthStrict.CloudRoute.Crop.P625L9645S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,1,3,5,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,9,0,2,7,10,11,1,3,4,5,2,0,3,1,1,2,1,0,2,0,3,1,1,11,1,0,0] [0]],[0,1,-2,314803579965265592]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P625L9645S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0625Block0059 : List (Ledger × CropRoute.Packet × Box) := [(P625L9610S0O0.localLedger,P625L9610S0O0.packet,P625L9610S0O0.box),(P625L9616S0O0.localLedger,P625L9616S0O0.packet,P625L9616S0O0.box),(P625L9629S0O0.localLedger,P625L9629S0O0.packet,P625L9629S0O0.box),(P625L9629S1O0.localLedger,P625L9629S1O0.packet,P625L9629S1O0.box),(P625L9629S3O0.localLedger,P625L9629S3O0.packet,P625L9629S3O0.box),(P625L9629S4O0.localLedger,P625L9629S4O0.packet,P625L9629S4O0.box),(P625L9629S7O0.localLedger,P625L9629S7O0.packet,P625L9629S7O0.box),(P625L9629S9O0.localLedger,P625L9629S9O0.packet,P625L9629S9O0.box),(P625L9629S11O0.localLedger,P625L9629S11O0.packet,P625L9629S11O0.box),(P625L9629S12O0.localLedger,P625L9629S12O0.packet,P625L9629S12O0.box),(P625L9629S13O0.localLedger,P625L9629S13O0.packet,P625L9629S13O0.box),(P625L9629S14O0.localLedger,P625L9629S14O0.packet,P625L9629S14O0.box),(P625L9629S15O0.localLedger,P625L9629S15O0.packet,P625L9629S15O0.box),(P625L9629S16O0.localLedger,P625L9629S16O0.packet,P625L9629S16O0.box),(P625L9645S0O0.localLedger,P625L9645S0O0.packet,P625L9645S0O0.box),(P625L9645S1O0.localLedger,P625L9645S1O0.packet,P625L9645S1O0.box)]
private theorem batchOK_Part0625Block0059 : CropRoute.batchPackets batchRows_Part0625Block0059 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P625L9610S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0059 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0059 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9610S0O0
namespace FifthStrict.CloudRoute.Crop.P625L9616S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0059 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0059 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9616S0O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0059 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0059 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9629S0O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0059 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0059 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9629S1O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0059 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0059 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9629S3O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0059 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0059 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9629S4O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0059 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0059 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9629S7O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0059 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0059 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9629S9O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0059 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0059 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9629S11O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0059 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0059 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9629S12O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0059 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0059 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9629S13O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0059 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0059 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9629S14O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0059 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0059 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9629S15O0
namespace FifthStrict.CloudRoute.Crop.P625L9629S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0059 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0059 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9629S16O0
namespace FifthStrict.CloudRoute.Crop.P625L9645S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0059 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0059 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9645S0O0
namespace FifthStrict.CloudRoute.Crop.P625L9645S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0059 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0059 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9645S1O0
