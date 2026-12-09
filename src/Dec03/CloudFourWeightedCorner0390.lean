import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0390
def c21470 : Cut := ⟨21470,[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-2719696793371279),(-8509498173296965,0),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f21470 : AnnotatedLeaf := [⟨⟨10565295206303554,[0, 9, 2, 1, 8, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨18386009970286713,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10540935271947904,[2, 7, 1, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10554776959301838,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨22010576630087923,[0, 9, 2, 1, 4]⟩,.terminal⟩]
def t21470 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) .done .done))
def c21478 : Cut := ⟨21478,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-2719696793371279),(-6458161865649292,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f21478 : AnnotatedLeaf := [⟨⟨8171842844876291,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4115760219927672,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14418256624973697,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26288706748677050,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19063027599473224,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t21478 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done .done))
def c21517 : Cut := ⟨21517,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f21517 : AnnotatedLeaf := [⟨⟨17234378999954707,[2, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18915323924298955,[2, 7, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5609151472853974,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17567971865005116,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨12730767775815182,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21517 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c21543 : Cut := ⟨21543,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-1359848396685640),(-6348258902646704,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f21543 : AnnotatedLeaf := [⟨⟨23268443607285143,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16474933192973115,[0, 9, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4941995435423864,[0, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16897227011062768,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10474994791183044,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t21543 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done .done) .done)
def c21574 : Cut := ⟨21574,[(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(0,7074237752028440),(-5439393586742557,-4759469388399738),(-2152720621883098,-1614540466412324),(-10878787173485114,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f21574 : AnnotatedLeaf := [⟨⟨12732932182498067,[0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2872869404844919,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6213747838934598,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14956950623147556,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35281093988502794,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21574 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) .done .done))
def c21578 : Cut := ⟨21578,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f21578 : AnnotatedLeaf := [⟨⟨20920244691030146,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2140834359317736,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21218806900889236,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13179394464736616,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14598313621954200,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t21578 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c21600 : Cut := ⟨21600,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21600 : AnnotatedLeaf := [⟨⟨13902452802409897,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3541315206759865,[0, 6, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4298431625133372,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6934684715802413,[0, 9, 6, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43380709687822386,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t21600 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) .done .done))
def c21771 : Cut := ⟨21771,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,7743329952018008)]⟩
def f21771 : AnnotatedLeaf := [⟨⟨1219593369951192,[0, 6, 2, 7, 1, 9, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨488805211172075,[0, 2, 7, 1, 5, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34223493367765861,[0, 6, 2, 7, 12, 1, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10669071688545850,[0, 6, 2, 1, 9, 3, 5, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25456630400492956,[0, 2, 12, 1, 9, 5, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t21771 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def cuts : List Cut := [c21470,c21478,c21517,c21543,c21574,c21578,c21600,c21771]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21470,t21470,c21470.box),(f21478,t21478,c21478.box),(f21517,t21517,c21517.box),(f21543,t21543,c21543.box),(f21574,t21574,c21574.box),(f21578,t21578,c21578.box),(f21600,t21600,c21600.box),(f21771,t21771,c21771.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21470 : FifthStrict.CornerKernel.rawCheck f21470 t21470 c21470.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21470 : StrictCut c21470 := physical c21470 f21470 t21470 check21470
theorem check21478 : FifthStrict.CornerKernel.rawCheck f21478 t21478 c21478.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21478 : StrictCut c21478 := physical c21478 f21478 t21478 check21478
theorem check21517 : FifthStrict.CornerKernel.rawCheck f21517 t21517 c21517.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21517 : StrictCut c21517 := physical c21517 f21517 t21517 check21517
theorem check21543 : FifthStrict.CornerKernel.rawCheck f21543 t21543 c21543.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21543 : StrictCut c21543 := physical c21543 f21543 t21543 check21543
theorem check21574 : FifthStrict.CornerKernel.rawCheck f21574 t21574 c21574.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21574 : StrictCut c21574 := physical c21574 f21574 t21574 check21574
theorem check21578 : FifthStrict.CornerKernel.rawCheck f21578 t21578 c21578.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21578 : StrictCut c21578 := physical c21578 f21578 t21578 check21578
theorem check21600 : FifthStrict.CornerKernel.rawCheck f21600 t21600 c21600.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21600 : StrictCut c21600 := physical c21600 f21600 t21600 check21600
theorem check21771 : FifthStrict.CornerKernel.rawCheck f21771 t21771 c21771.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21771 : StrictCut c21771 := physical c21771 f21771 t21771 check21771
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21470
  · exact area21478
  · exact area21517
  · exact area21543
  · exact area21574
  · exact area21578
  · exact area21600
  · exact area21771
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0390
