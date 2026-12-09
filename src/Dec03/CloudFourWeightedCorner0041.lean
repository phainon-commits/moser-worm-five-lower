import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0041
def c7902 : Cut := ⟨7902,[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7902 : AnnotatedLeaf := [⟨⟨25624561488089475,[0, 2, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨3086710042927665,[2, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43346322506910794,[5, 0, 2, 7, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩]
def t7902 : CornerProof.Search := (.branch (1,0) .done .done)
def c7909 : Cut := ⟨7909,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f7909 : AnnotatedLeaf := [⟨⟨26143388775241513,[0, 9, 7, 8, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨38763524666163587,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7150680596522834,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t7909 : CornerProof.Search := (.branch (2,3) .done .done)
def c7923 : Cut := ⟨7923,[(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f7923 : AnnotatedLeaf := [⟨⟨43793345122179977,[0, 6, 7, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨27716551249141466,[0, 9, 2, 10, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨547697666606491,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t7923 : CornerProof.Search := (.branch (1,0) .done .done)
def c8022 : Cut := ⟨8022,[(66026219018932111,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f8022 : AnnotatedLeaf := [⟨⟨39807708451121034,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11530581041878646,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨20719304544928255,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t8022 : CornerProof.Search := (.branch (0,3) .done .done)
def c8028 : Cut := ⟨8028,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f8028 : AnnotatedLeaf := [⟨⟨12123477699036557,[2, 7, 10, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23358046288722584,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨36576070050168794,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t8028 : CornerProof.Search := (.branch (2,3) .done .done)
def c8170 : Cut := ⟨8170,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f8170 : AnnotatedLeaf := [⟨⟨3181269350086193,[0, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26348993086210536,[2, 7, 10, 11, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42527331601631205,[0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8170 : CornerProof.Search := (.branch (2,0) .done .done)
def c8257 : Cut := ⟨8257,[(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f8257 : AnnotatedLeaf := [⟨⟨33412908451821047,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11186277524530569,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27458408061576319,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t8257 : CornerProof.Search := (.branch (2,0) .done .done)
def c8529 : Cut := ⟨8529,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-151320947479648)]⟩
def f8529 : AnnotatedLeaf := [⟨⟨17913657381330942,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨7435960502429069,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨46707976154167924,[6, 2, 10, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t8529 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c7902,c7909,c7923,c8022,c8028,c8170,c8257,c8529]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7902,t7902,c7902.box),(f7909,t7909,c7909.box),(f7923,t7923,c7923.box),(f8022,t8022,c8022.box),(f8028,t8028,c8028.box),(f8170,t8170,c8170.box),(f8257,t8257,c8257.box),(f8529,t8529,c8529.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7902 : FifthStrict.CornerKernel.rawCheck f7902 t7902 c7902.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7902 : StrictCut c7902 := physical c7902 f7902 t7902 check7902
theorem check7909 : FifthStrict.CornerKernel.rawCheck f7909 t7909 c7909.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7909 : StrictCut c7909 := physical c7909 f7909 t7909 check7909
theorem check7923 : FifthStrict.CornerKernel.rawCheck f7923 t7923 c7923.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7923 : StrictCut c7923 := physical c7923 f7923 t7923 check7923
theorem check8022 : FifthStrict.CornerKernel.rawCheck f8022 t8022 c8022.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8022 : StrictCut c8022 := physical c8022 f8022 t8022 check8022
theorem check8028 : FifthStrict.CornerKernel.rawCheck f8028 t8028 c8028.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8028 : StrictCut c8028 := physical c8028 f8028 t8028 check8028
theorem check8170 : FifthStrict.CornerKernel.rawCheck f8170 t8170 c8170.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8170 : StrictCut c8170 := physical c8170 f8170 t8170 check8170
theorem check8257 : FifthStrict.CornerKernel.rawCheck f8257 t8257 c8257.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8257 : StrictCut c8257 := physical c8257 f8257 t8257 check8257
theorem check8529 : FifthStrict.CornerKernel.rawCheck f8529 t8529 c8529.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8529 : StrictCut c8529 := physical c8529 f8529 t8529 check8529
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7902
  · exact area7909
  · exact area7923
  · exact area8022
  · exact area8028
  · exact area8170
  · exact area8257
  · exact area8529
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0041
