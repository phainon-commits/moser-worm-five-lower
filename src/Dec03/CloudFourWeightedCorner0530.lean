import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0530
def c15918 : Cut := ⟨15918,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15918 : AnnotatedLeaf := [⟨⟨12884866327218112,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26233895897365422,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4175972406020921,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28762859407323479,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t15918 : CornerProof.Search := (.branch (0,3) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)
def c15974 : Cut := ⟨15974,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15974 : AnnotatedLeaf := [⟨⟨38167386320132485,[2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5916419620991265,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26059348461719990,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1914439635084194,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩]
def t15974 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)
def c16050 : Cut := ⟨16050,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f16050 : AnnotatedLeaf := [⟨⟨11762851058154939,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32214691937302837,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27426979160588768,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨653071881881390,[4, 0, 9, 2, 7, 1, 8]⟩,(.rotate 4 .terminal)⟩]
def t16050 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) .done .done)))
def c16124 : Cut := ⟨16124,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2350014314358943)]⟩
def f16124 : AnnotatedLeaf := [⟨⟨21204850209629174,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨18844133615534058,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5403509259796129,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨26605100952968573,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t16124 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) (.branch (1,3) .done .done) .done))
def c16171 : Cut := ⟨16171,[(70152857707615368,70742377520284405),(343100530973379353,343984810692382908),(1768559438007110,3537118876014220),(-13598483966856393,-12918559768513574),(-7534522176590841,-6458161865649292),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f16171 : AnnotatedLeaf := [⟨⟨24723701002973109,[6, 2, 10, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨10359073444170294,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13099860777481321,[2, 7, 1, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨23874958813303210,[6, 2, 7, 1, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t16171 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,3) .done .done)))
def c16452 : Cut := ⟨16452,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f16452 : AnnotatedLeaf := [⟨⟨25089574204610522,[0, 9, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨22720431265165487,[7, 0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19036077338727098,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5211511229424827,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t16452 : CornerProof.Search := (.branch (0,0) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c16515 : Cut := ⟨16515,[(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(0,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f16515 : AnnotatedLeaf := [⟨⟨7487183860642845,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18174993539369696,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28858433141195299,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17536983496720094,[0, 9, 7, 8, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t16515 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done (.branch (2,1) .done .done)))
def c16576 : Cut := ⟨16576,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-2719696793371279,0),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f16576 : AnnotatedLeaf := [⟨⟨18266520537030913,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6963338273956407,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20797064056382404,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26030671170558209,[0, 9, 2, 7, 1, 11, 5]⟩,.terminal⟩]
def t16576 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)
def cuts : List Cut := [c15918,c15974,c16050,c16124,c16171,c16452,c16515,c16576]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15918,t15918,c15918.box),(f15974,t15974,c15974.box),(f16050,t16050,c16050.box),(f16124,t16124,c16124.box),(f16171,t16171,c16171.box),(f16452,t16452,c16452.box),(f16515,t16515,c16515.box),(f16576,t16576,c16576.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15918 : FifthStrict.CornerKernel.rawCheck f15918 t15918 c15918.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15918 : StrictCut c15918 := physical c15918 f15918 t15918 check15918
theorem check15974 : FifthStrict.CornerKernel.rawCheck f15974 t15974 c15974.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15974 : StrictCut c15974 := physical c15974 f15974 t15974 check15974
theorem check16050 : FifthStrict.CornerKernel.rawCheck f16050 t16050 c16050.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16050 : StrictCut c16050 := physical c16050 f16050 t16050 check16050
theorem check16124 : FifthStrict.CornerKernel.rawCheck f16124 t16124 c16124.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16124 : StrictCut c16124 := physical c16124 f16124 t16124 check16124
theorem check16171 : FifthStrict.CornerKernel.rawCheck f16171 t16171 c16171.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16171 : StrictCut c16171 := physical c16171 f16171 t16171 check16171
theorem check16452 : FifthStrict.CornerKernel.rawCheck f16452 t16452 c16452.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16452 : StrictCut c16452 := physical c16452 f16452 t16452 check16452
theorem check16515 : FifthStrict.CornerKernel.rawCheck f16515 t16515 c16515.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16515 : StrictCut c16515 := physical c16515 f16515 t16515 check16515
theorem check16576 : FifthStrict.CornerKernel.rawCheck f16576 t16576 c16576.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16576 : StrictCut c16576 := physical c16576 f16576 t16576 check16576
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15918
  · exact area15974
  · exact area16050
  · exact area16124
  · exact area16171
  · exact area16452
  · exact area16515
  · exact area16576
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0530
