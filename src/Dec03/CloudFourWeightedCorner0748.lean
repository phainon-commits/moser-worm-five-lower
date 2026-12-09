import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0748
def c21861 : Cut := ⟨21861,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f21861 : AnnotatedLeaf := [⟨⟨17285768530416128,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3513686376136998,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13739488631030923,[0, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨36226885110187197,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨1291765390156686,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t21861 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) (.branch (1,1) .done (.branch (0,1) .done .done)) .done))
def c25437 : Cut := ⟨25437,[(71190887830720333,71232063598742005),(344604553604916212,344728080908981231),(3537118876014220,3597886077638097),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25437 : AnnotatedLeaf := [⟨⟨8041410024813951,[12, 0, 9, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5868082660418263,[0, 6, 2, 7, 1, 3, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21361756074197177,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨12898851998529800,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23887493279968743,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t25437 : CornerProof.Search := (.branch (1,0) (.branch (2,1) .done (.branch (1,1) .done .done)) (.branch (1,1) .done .done))
def c25871 : Cut := ⟨25871,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f25871 : AnnotatedLeaf := [⟨⟨5224488364541005,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28100688669589903,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨198311073447757,[2, 7, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18280924759740576,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20253181170608693,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩]
def t25871 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done (.branch (1,1) .done .done))) .done)
def c25873 : Cut := ⟨25873,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f25873 : AnnotatedLeaf := [⟨⟨10832243083825788,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25094149861831930,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7364294397299549,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25601340207834813,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3165566487135854,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t25873 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done (.branch (2,0) .done .done))) .done)
def c25877 : Cut := ⟨25877,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f25877 : AnnotatedLeaf := [⟨⟨242147239163594,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨95437040806940,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14388592689624696,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32289723812881998,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25041693255450704,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25877 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) (.branch (0,0) (.branch (1,1) .done .done) .done) .done))
def c25895 : Cut := ⟨25895,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def f25895 : AnnotatedLeaf := [⟨⟨36174186689705572,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8394891578785956,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11293722470071612,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8045682823967618,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8149110475397175,[0, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t25895 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (0,3) .done .done) .done)) .done)
def c25921 : Cut := ⟨25921,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,10611356628042660),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f25921 : AnnotatedLeaf := [⟨⟨266673842758781,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨380780645911648,[0, 6, 2, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨320899271996774,[9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨49662245109492064,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨21426995167768667,[0, 6, 2, 1, 3, 5]⟩,.terminal⟩]
def t25921 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done) .done)
def c25954 : Cut := ⟨25954,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-6799241983428197),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-2152720621883098,-1614540466412324)]⟩
def f25954 : AnnotatedLeaf := [⟨⟨8031218118624414,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13227676655573448,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9420475920207450,[2, 7, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5822380197634921,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨35555843145887700,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25954 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (1,3) (.branch (1,1) .done .done) .done) .done))
def cuts : List Cut := [c21861,c25437,c25871,c25873,c25877,c25895,c25921,c25954]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21861,t21861,c21861.box),(f25437,t25437,c25437.box),(f25871,t25871,c25871.box),(f25873,t25873,c25873.box),(f25877,t25877,c25877.box),(f25895,t25895,c25895.box),(f25921,t25921,c25921.box),(f25954,t25954,c25954.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21861 : FifthStrict.CornerKernel.rawCheck f21861 t21861 c21861.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21861 : StrictCut c21861 := physical c21861 f21861 t21861 check21861
theorem check25437 : FifthStrict.CornerKernel.rawCheck f25437 t25437 c25437.box = true := check_of_batch batchCheckOK 1 rfl
theorem area25437 : StrictCut c25437 := physical c25437 f25437 t25437 check25437
theorem check25871 : FifthStrict.CornerKernel.rawCheck f25871 t25871 c25871.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25871 : StrictCut c25871 := physical c25871 f25871 t25871 check25871
theorem check25873 : FifthStrict.CornerKernel.rawCheck f25873 t25873 c25873.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25873 : StrictCut c25873 := physical c25873 f25873 t25873 check25873
theorem check25877 : FifthStrict.CornerKernel.rawCheck f25877 t25877 c25877.box = true := check_of_batch batchCheckOK 4 rfl
theorem area25877 : StrictCut c25877 := physical c25877 f25877 t25877 check25877
theorem check25895 : FifthStrict.CornerKernel.rawCheck f25895 t25895 c25895.box = true := check_of_batch batchCheckOK 5 rfl
theorem area25895 : StrictCut c25895 := physical c25895 f25895 t25895 check25895
theorem check25921 : FifthStrict.CornerKernel.rawCheck f25921 t25921 c25921.box = true := check_of_batch batchCheckOK 6 rfl
theorem area25921 : StrictCut c25921 := physical c25921 f25921 t25921 check25921
theorem check25954 : FifthStrict.CornerKernel.rawCheck f25954 t25954 c25954.box = true := check_of_batch batchCheckOK 7 rfl
theorem area25954 : StrictCut c25954 := physical c25954 f25954 t25954 check25954
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21861
  · exact area25437
  · exact area25871
  · exact area25873
  · exact area25877
  · exact area25895
  · exact area25921
  · exact area25954
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0748
