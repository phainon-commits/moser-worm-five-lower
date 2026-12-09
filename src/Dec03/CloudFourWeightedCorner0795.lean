import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0795
def c4892 : Cut := ⟨4892,[(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-4843621399236970,-4574531321501583),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f4892 : AnnotatedLeaf := [⟨⟨28348225628473294,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨43709368409454641,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t4892 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (1,0) (.branch (2,1) .done (.branch (0,1) .done .done)) .done) .done))
def c5077 : Cut := ⟨5077,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f5077 : AnnotatedLeaf := [⟨⟨39737092441309428,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨32320501596618507,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t5077 : CornerProof.Search := (.branch (0,3) (.branch (0,1) .done (.branch (2,3) .done (.branch (1,3) .done (.branch (1,1) .done .done)))) .done)
def c5184 : Cut := ⟨5184,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f5184 : AnnotatedLeaf := [⟨⟨48499161921254149,[0, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨23558432116673786,[0, 2, 1, 5]⟩,.terminal⟩]
def t5184 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (0,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done) .done)
def c6252 : Cut := ⟨6252,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6252 : AnnotatedLeaf := [⟨⟨31422329627669588,[9, 2, 10, 1, 8, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40635264410258347,[5, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t6252 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)) .done)
def c6304 : Cut := ⟨6304,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6304 : AnnotatedLeaf := [⟨⟨40257504419069548,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31800089618858387,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t6304 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done .done) .done))) .done)
def c6619 : Cut := ⟨6619,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6619 : AnnotatedLeaf := [⟨⟨1771867126124656,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨70285726911803279,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t6619 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) (.branch (0,3) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done))
def c6857 : Cut := ⟨6857,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6857 : AnnotatedLeaf := [⟨⟨68486944833153575,[9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3570649204774360,[0, 6, 2, 7, 1, 8, 12]⟩,(.rotate 1 .terminal)⟩]
def t6857 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done))
def c6954 : Cut := ⟨6954,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6954 : AnnotatedLeaf := [⟨⟨30874584114820655,[0, 9, 7, 1, 3, 5, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨41183009923107280,[0, 6, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6954 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (1,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done))) .done)
def cuts : List Cut := [c4892,c5077,c5184,c6252,c6304,c6619,c6857,c6954]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4892,t4892,c4892.box),(f5077,t5077,c5077.box),(f5184,t5184,c5184.box),(f6252,t6252,c6252.box),(f6304,t6304,c6304.box),(f6619,t6619,c6619.box),(f6857,t6857,c6857.box),(f6954,t6954,c6954.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4892 : FifthStrict.CornerKernel.rawCheck f4892 t4892 c4892.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4892 : StrictCut c4892 := physical c4892 f4892 t4892 check4892
theorem check5077 : FifthStrict.CornerKernel.rawCheck f5077 t5077 c5077.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5077 : StrictCut c5077 := physical c5077 f5077 t5077 check5077
theorem check5184 : FifthStrict.CornerKernel.rawCheck f5184 t5184 c5184.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5184 : StrictCut c5184 := physical c5184 f5184 t5184 check5184
theorem check6252 : FifthStrict.CornerKernel.rawCheck f6252 t6252 c6252.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6252 : StrictCut c6252 := physical c6252 f6252 t6252 check6252
theorem check6304 : FifthStrict.CornerKernel.rawCheck f6304 t6304 c6304.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6304 : StrictCut c6304 := physical c6304 f6304 t6304 check6304
theorem check6619 : FifthStrict.CornerKernel.rawCheck f6619 t6619 c6619.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6619 : StrictCut c6619 := physical c6619 f6619 t6619 check6619
theorem check6857 : FifthStrict.CornerKernel.rawCheck f6857 t6857 c6857.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6857 : StrictCut c6857 := physical c6857 f6857 t6857 check6857
theorem check6954 : FifthStrict.CornerKernel.rawCheck f6954 t6954 c6954.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6954 : StrictCut c6954 := physical c6954 f6954 t6954 check6954
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4892
  · exact area5077
  · exact area5184
  · exact area6252
  · exact area6304
  · exact area6619
  · exact area6857
  · exact area6954
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0795
