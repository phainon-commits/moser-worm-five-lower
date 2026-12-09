import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0292
def c29799 : Cut := ⟨29799,[(66026219018932111,75458536021636699),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f29799 : AnnotatedLeaf := [⟨⟨309918342552922,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨49128433490984348,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22619242204390664,[0, 9, 2, 8, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t29799 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c29854 : Cut := ⟨29854,[(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29854 : AnnotatedLeaf := [⟨⟨9318923063361124,[2, 10, 1, 3, 5, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨27430209330984091,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35308461643582719,[0, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t29854 : CornerProof.Search := (.branch (1,1) (.branch (0,3) .done .done) .done)
def c30262 : Cut := ⟨30262,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30262 : AnnotatedLeaf := [⟨⟨2280275245466780,[0, 6, 2, 1, 11]⟩,.terminal⟩,⟨⟨19749072099637647,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨50028246692823508,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30262 : CornerProof.Search := (.branch (0,0) (.branch (1,1) .done .done) .done)
def c30284 : Cut := ⟨30284,[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,10611356628042660),(2039772595028458,2719696793371278),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30284 : AnnotatedLeaf := [⟨⟨30108653467429241,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16444902470081868,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨25504038100416825,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t30284 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done .done))
def c30316 : Cut := ⟨30316,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f30316 : AnnotatedLeaf := [⟨⟨2834713539707550,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6729464327694424,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨62493416170525961,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t30316 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c30358 : Cut := ⟨30358,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30358 : AnnotatedLeaf := [⟨⟨23685910647438165,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38369883325364018,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10001800065125751,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30358 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done .done) .done)
def c30363 : Cut := ⟨30363,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f30363 : AnnotatedLeaf := [⟨⟨19725118622444846,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16507882376030204,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35824593039452885,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t30363 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c30392 : Cut := ⟨30392,[(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]⟩
def f30392 : AnnotatedLeaf := [⟨⟨23238430803496381,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13562956893301756,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨35256206341129798,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t30392 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def cuts : List Cut := [c29799,c29854,c30262,c30284,c30316,c30358,c30363,c30392]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29799,t29799,c29799.box),(f29854,t29854,c29854.box),(f30262,t30262,c30262.box),(f30284,t30284,c30284.box),(f30316,t30316,c30316.box),(f30358,t30358,c30358.box),(f30363,t30363,c30363.box),(f30392,t30392,c30392.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29799 : FifthStrict.CornerKernel.rawCheck f29799 t29799 c29799.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29799 : StrictCut c29799 := physical c29799 f29799 t29799 check29799
theorem check29854 : FifthStrict.CornerKernel.rawCheck f29854 t29854 c29854.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29854 : StrictCut c29854 := physical c29854 f29854 t29854 check29854
theorem check30262 : FifthStrict.CornerKernel.rawCheck f30262 t30262 c30262.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30262 : StrictCut c30262 := physical c30262 f30262 t30262 check30262
theorem check30284 : FifthStrict.CornerKernel.rawCheck f30284 t30284 c30284.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30284 : StrictCut c30284 := physical c30284 f30284 t30284 check30284
theorem check30316 : FifthStrict.CornerKernel.rawCheck f30316 t30316 c30316.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30316 : StrictCut c30316 := physical c30316 f30316 t30316 check30316
theorem check30358 : FifthStrict.CornerKernel.rawCheck f30358 t30358 c30358.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30358 : StrictCut c30358 := physical c30358 f30358 t30358 check30358
theorem check30363 : FifthStrict.CornerKernel.rawCheck f30363 t30363 c30363.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30363 : StrictCut c30363 := physical c30363 f30363 t30363 check30363
theorem check30392 : FifthStrict.CornerKernel.rawCheck f30392 t30392 c30392.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30392 : StrictCut c30392 := physical c30392 f30392 t30392 check30392
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29799
  · exact area29854
  · exact area30262
  · exact area30284
  · exact area30316
  · exact area30358
  · exact area30363
  · exact area30392
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0292
