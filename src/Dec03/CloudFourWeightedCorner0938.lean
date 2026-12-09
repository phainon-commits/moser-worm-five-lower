import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0938
def c17847 : Cut := ⟨17847,[(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f17847 : AnnotatedLeaf := [⟨⟨43322183616518242,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16331564754075839,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5051411582372543,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7352434084961310,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t17847 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (0,1) .done (.branch (1,3) (.branch (1,0) .done .done) (.branch (1,0) .done .done))) .done) .done)
def c17937 : Cut := ⟨17937,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17937 : AnnotatedLeaf := [⟨⟨6263133670193130,[9, 2, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨19864338545401599,[9, 2, 1, 7, 4]⟩,.terminal⟩,⟨⟨4030644929189588,[0, 5, 6, 10, 1, 4]⟩,.terminal⟩,⟨⟨41899476893143617,[0, 5, 6, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17937 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (2,3) (.branch (0,0) .done (.branch (2,0) (.branch (2,1) .done .done) .done)) .done) .done) .done)
def c18360 : Cut := ⟨18360,[(0,9432317002704587),(313035020527258482,314803579965265592),(0,14148475504056880),(-20397725950284588,-19717801751941769),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,6458161865649291)]⟩
def f18360 : AnnotatedLeaf := [⟨⟨7452130947107120,[4, 2, 7, 1, 11]⟩,.terminal⟩,⟨⟨6333086527703671,[4, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨19526207040535185,[2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨38746169522581958,[5, 2, 7, 10, 1, 11]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩]
def t18360 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (2,1) (.branch (0,0) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done)) .done)
def c18523 : Cut := ⟨18523,[(62489100142917890,63668139768255964),(311266461089251372,318340698841279812),(3537118876014220,4421398595017775),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,9518938776799473),(-12751798950287424,-9687242798473938),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def f18523 : AnnotatedLeaf := [⟨⟨16865286257526358,[0, 2, 3, 5, 12]⟩,.terminal⟩,⟨⟨18455060817098221,[0, 6, 7, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19422178933174509,[0, 2, 10, 3, 5, 12]⟩,.terminal⟩,⟨⟨17315068030128847,[0, 6, 7, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t18523 : CornerProof.Search := (.branch (0,0) (.branch (2,1) (.branch (2,3) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (2,0) .done .done)))) .done) .done)
def c18736 : Cut := ⟨18736,[(68384298269608258,69563337894946331),(344869090411386463,346637649849393573),(0,14148475504056880),(-8159090380113836,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18736 : AnnotatedLeaf := [⟨⟨12623089315528906,[0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨47371981118619907,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5955816239923954,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨6106707363855167,[0, 6, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t18736 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done .done) (.branch (0,1) (.branch (0,0) .done .done) .done))) .done)
def c18919 : Cut := ⟨18919,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18919 : AnnotatedLeaf := [⟨⟨24867967919618308,[0, 9, 6, 2, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18517007073367964,[0, 9, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10498828200699059,[0, 6, 2, 10, 1, 3, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18173790844242603,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t18919 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)) .done)
def c19061 : Cut := ⟨19061,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-15824016986074964,-12916323731298583),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f19061 : AnnotatedLeaf := [⟨⟨19659810827080758,[0, 8, 2, 1, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17063187395519944,[11, 5, 1, 7]⟩,.terminal⟩,⟨⟨18813569973521440,[2, 12, 1, 7, 0, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨16521025841805792,[0, 2, 3, 1, 7]⟩,.terminal⟩]
def t19061 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,1) (.branch (2,3) .done (.branch (0,3) .done .done)) .done) .done)))
def c19183 : Cut := ⟨19183,[(56593902016227524,75458536021636699),(206921454246831877,208690013684838987),(0,14148475504056880),(2719696793371278,5439393586742556),(-6730631804833028,0),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19183 : AnnotatedLeaf := [⟨⟨556365474036948,[0, 7, 8, 1, 3, 6, 4]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨39891610760517711,[0, 7, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15685989856375788,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨15923627946997486,[0, 2, 1, 3, 6, 4]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩]
def t19183 : CornerProof.Search := (.branch (0,0) .done (.branch (0,2) (.branch (1,3) .done (.branch (1,1) .done (.branch (0,3) (.branch (0,1) .done .done) .done))) .done))
def cuts : List Cut := [c17847,c17937,c18360,c18523,c18736,c18919,c19061,c19183]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17847,t17847,c17847.box),(f17937,t17937,c17937.box),(f18360,t18360,c18360.box),(f18523,t18523,c18523.box),(f18736,t18736,c18736.box),(f18919,t18919,c18919.box),(f19061,t19061,c19061.box),(f19183,t19183,c19183.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17847 : FifthStrict.CornerKernel.rawCheck f17847 t17847 c17847.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17847 : StrictCut c17847 := physical c17847 f17847 t17847 check17847
theorem check17937 : FifthStrict.CornerKernel.rawCheck f17937 t17937 c17937.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17937 : StrictCut c17937 := physical c17937 f17937 t17937 check17937
theorem check18360 : FifthStrict.CornerKernel.rawCheck f18360 t18360 c18360.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18360 : StrictCut c18360 := physical c18360 f18360 t18360 check18360
theorem check18523 : FifthStrict.CornerKernel.rawCheck f18523 t18523 c18523.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18523 : StrictCut c18523 := physical c18523 f18523 t18523 check18523
theorem check18736 : FifthStrict.CornerKernel.rawCheck f18736 t18736 c18736.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18736 : StrictCut c18736 := physical c18736 f18736 t18736 check18736
theorem check18919 : FifthStrict.CornerKernel.rawCheck f18919 t18919 c18919.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18919 : StrictCut c18919 := physical c18919 f18919 t18919 check18919
theorem check19061 : FifthStrict.CornerKernel.rawCheck f19061 t19061 c19061.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19061 : StrictCut c19061 := physical c19061 f19061 t19061 check19061
theorem check19183 : FifthStrict.CornerKernel.rawCheck f19183 t19183 c19183.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19183 : StrictCut c19183 := physical c19183 f19183 t19183 check19183
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17847
  · exact area17937
  · exact area18360
  · exact area18523
  · exact area18736
  · exact area18919
  · exact area19061
  · exact area19183
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0938
