import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1020
def c27001 : Cut := ⟨27001,[(61310060517579817,66026219018932111),(339563412097365133,360786125353450453),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-13598483966856393),(-12916323731298583,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f27001 : AnnotatedLeaf := [⟨⟨14580499788907739,[2, 7, 1, 11, 4, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21053815661286898,[4, 9, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨8586402946157038,[4, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27836875641576259,[2, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t27001 : CornerProof.Search := (.branch (2,3) (.branch (1,3) (.branch (0,3) .done (.branch (2,1) (.branch (2,0) .done (.branch (1,0) .done (.branch (1,2) (.branch (1,1) .done .done) .done))) .done)) .done) .done)
def c27312 : Cut := ⟨27312,[(68384298269608258,70742377520284405),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-5439393586742557,-1359848396685640),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27312 : AnnotatedLeaf := [⟨⟨6902610295429063,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32375758818491303,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨17771642455948509,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15007582468059058,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t27312 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (1,1) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (0,1) .done (.branch (2,1) (.branch (0,0) .done .done) .done)))))) .done)
def c27794 : Cut := ⟨27794,[(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f27794 : AnnotatedLeaf := [⟨⟨14002070106322253,[0, 9, 2, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30100001409955512,[0, 9, 8, 10, 3, 1, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1589728513179544,[0, 9, 8, 3, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨26365794008470625,[0, 9, 2, 10, 3, 1, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t27794 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done (.branch (1,3) (.branch (0,0) (.branch (2,0) .done (.branch (2,3) (.branch (1,2) (.branch (1,1) .done .done) .done) .done)) .done) .done)))
def c27953 : Cut := ⟨27953,[(56593902016227524,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-31906382064054),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27953 : AnnotatedLeaf := [⟨⟨31908808387360555,[9, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨2220542238197911,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7384670555511218,[9, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨30543572856858250,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t27953 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (0,0) .done (.branch (1,0) .done .done))))))))
def c28452 : Cut := ⟨28452,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-6458161865649292,-2152720621883098)]⟩
def f28452 : AnnotatedLeaf := [⟨⟨38579031318171201,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21435601395707584,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6203276206992948,[0, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5839685117056201,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 4 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩]
def t28452 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,0) (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (1,3) .done .done) .done))) .done)) .done))
def c28904 : Cut := ⟨28904,[(70742377520284405,75458536021636699),(339563412097365133,360786125353450453),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-64941186050742)]⟩
def f28904 : AnnotatedLeaf := [⟨⟨15839052179197999,[2, 10, 11, 0, 6]⟩,.terminal⟩,⟨⟨6407661604312163,[0, 9, 2, 7, 10, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28660588337701678,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21150291916716093,[0, 9, 2, 10, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t28904 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (2,1) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (1,2) (.branch (2,0) .done .done) .done)))))) .done)
def c29021 : Cut := ⟨29021,[(66026219018932111,70742377520284405),(84890853024341283,86659412462348393),(0,14148475504056880),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(5439393586742556,6119317785085375),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f29021 : AnnotatedLeaf := [⟨⟨33946804888796769,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨606587455909928,[0, 9, 2, 1, 7]⟩,.terminal⟩,⟨⟨31291449041717897,[0, 9, 8, 2, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨6212752651503340,[0, 9, 8, 5, 11, 7]⟩,(.rotate 4 .terminal)⟩]
def t29021 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) (.branch (2,0) .done (.branch (1,0) .done (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)))) (.branch (1,1) .done .done)))
def c29359 : Cut := ⟨29359,[(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f29359 : AnnotatedLeaf := [⟨⟨2163961966840984,[4, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨38577869500103965,[4, 0, 2, 1]⟩,.terminal⟩,⟨⟨29109545310422221,[0, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2206217260560765,[4, 0, 8, 1, 6]⟩,.terminal⟩]
def t29359 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done (.branch (1,1) (.branch (0,0) (.branch (1,2) (.branch (0,3) .done .done) .done) .done) (.branch (1,2) (.branch (1,0) .done .done) .done))) .done)
def cuts : List Cut := [c27001,c27312,c27794,c27953,c28452,c28904,c29021,c29359]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27001,t27001,c27001.box),(f27312,t27312,c27312.box),(f27794,t27794,c27794.box),(f27953,t27953,c27953.box),(f28452,t28452,c28452.box),(f28904,t28904,c28904.box),(f29021,t29021,c29021.box),(f29359,t29359,c29359.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27001 : FifthStrict.CornerKernel.rawCheck f27001 t27001 c27001.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27001 : StrictCut c27001 := physical c27001 f27001 t27001 check27001
theorem check27312 : FifthStrict.CornerKernel.rawCheck f27312 t27312 c27312.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27312 : StrictCut c27312 := physical c27312 f27312 t27312 check27312
theorem check27794 : FifthStrict.CornerKernel.rawCheck f27794 t27794 c27794.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27794 : StrictCut c27794 := physical c27794 f27794 t27794 check27794
theorem check27953 : FifthStrict.CornerKernel.rawCheck f27953 t27953 c27953.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27953 : StrictCut c27953 := physical c27953 f27953 t27953 check27953
theorem check28452 : FifthStrict.CornerKernel.rawCheck f28452 t28452 c28452.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28452 : StrictCut c28452 := physical c28452 f28452 t28452 check28452
theorem check28904 : FifthStrict.CornerKernel.rawCheck f28904 t28904 c28904.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28904 : StrictCut c28904 := physical c28904 f28904 t28904 check28904
theorem check29021 : FifthStrict.CornerKernel.rawCheck f29021 t29021 c29021.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29021 : StrictCut c29021 := physical c29021 f29021 t29021 check29021
theorem check29359 : FifthStrict.CornerKernel.rawCheck f29359 t29359 c29359.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29359 : StrictCut c29359 := physical c29359 f29359 t29359 check29359
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27001
  · exact area27312
  · exact area27794
  · exact area27953
  · exact area28452
  · exact area28904
  · exact area29021
  · exact area29359
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1020
