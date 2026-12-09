import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0935
def c12101 : Cut := ⟨12101,[(66026219018932111,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f12101 : AnnotatedLeaf := [⟨⟨25813767147980129,[0, 9, 6, 7, 1, 3, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨27066903183840788,[0, 6, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12103904622710440,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7073019083396576,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12101 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (1,0) .done (.branch (1,1) .done (.branch (0,0) (.branch (1,3) .done .done) .done))) .done) .done)
def c12102 : Cut := ⟨12102,[(66026219018932111,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f12102 : AnnotatedLeaf := [⟨⟨25813767147980129,[0, 9, 6, 7, 1, 3, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨27066903183840788,[0, 6, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12103904622710440,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨7073019083396576,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t12102 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (1,0) .done (.branch (1,1) .done (.branch (0,0) (.branch (1,3) .done .done) .done))) .done) .done)
def c12105 : Cut := ⟨12105,[(66026219018932111,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f12105 : AnnotatedLeaf := [⟨⟨9575405665532182,[0, 9, 2, 10, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨7596131707723644,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16974465185824053,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37911591478848055,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12105 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (0,1) (.branch (1,3) .done (.branch (0,0) (.branch (1,1) .done .done) .done)) .done)) .done)
def c12106 : Cut := ⟨12106,[(66026219018932111,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f12106 : AnnotatedLeaf := [⟨⟨9575405665532182,[0, 9, 2, 10, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨7596131707723644,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16974465185824053,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨37911591478848055,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12106 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,1) (.branch (0,0) (.branch (1,1) .done .done) .done) .done))) .done)
def c12121 : Cut := ⟨12121,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7517612420997960,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f12121 : AnnotatedLeaf := [⟨⟨9107843609543240,[2, 10, 1, 3, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨22053971010254256,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨8127524974584768,[2, 7, 10, 1, 3, 5, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨32768254443545670,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t12121 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done (.branch (0,0) (.branch (0,3) (.branch (1,0) .done .done) .done) .done)) .done))
def c12616 : Cut := ⟨12616,[(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f12616 : AnnotatedLeaf := [⟨⟨3273925111783021,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22125665145787857,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨18999111000352107,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨27658892780004949,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t12616 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done (.branch (2,0) (.branch (2,3) .done (.branch (2,1) (.branch (1,3) .done .done) .done)) .done)))
def c13245 : Cut := ⟨13245,[(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f13245 : AnnotatedLeaf := [⟨⟨21610490220294329,[9, 2, 1, 11, 6, 4, 12]⟩,.terminal⟩,⟨⟨24296295442200003,[9, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13008130137126355,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13142678238307247,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t13245 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done (.branch (0,3) (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done) .done)) .done)
def c13282 : Cut := ⟨13282,[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f13282 : AnnotatedLeaf := [⟨⟨3087064137031832,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4177652653352322,[0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨52862414449118635,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11930462798425145,[0, 8, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t13282 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (1,1) (.branch (2,0) (.branch (1,0) .done .done) .done) (.branch (1,0) .done .done))))
def cuts : List Cut := [c12101,c12102,c12105,c12106,c12121,c12616,c13245,c13282]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12101,t12101,c12101.box),(f12102,t12102,c12102.box),(f12105,t12105,c12105.box),(f12106,t12106,c12106.box),(f12121,t12121,c12121.box),(f12616,t12616,c12616.box),(f13245,t13245,c13245.box),(f13282,t13282,c13282.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12101 : FifthStrict.CornerKernel.rawCheck f12101 t12101 c12101.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12101 : StrictCut c12101 := physical c12101 f12101 t12101 check12101
theorem check12102 : FifthStrict.CornerKernel.rawCheck f12102 t12102 c12102.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12102 : StrictCut c12102 := physical c12102 f12102 t12102 check12102
theorem check12105 : FifthStrict.CornerKernel.rawCheck f12105 t12105 c12105.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12105 : StrictCut c12105 := physical c12105 f12105 t12105 check12105
theorem check12106 : FifthStrict.CornerKernel.rawCheck f12106 t12106 c12106.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12106 : StrictCut c12106 := physical c12106 f12106 t12106 check12106
theorem check12121 : FifthStrict.CornerKernel.rawCheck f12121 t12121 c12121.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12121 : StrictCut c12121 := physical c12121 f12121 t12121 check12121
theorem check12616 : FifthStrict.CornerKernel.rawCheck f12616 t12616 c12616.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12616 : StrictCut c12616 := physical c12616 f12616 t12616 check12616
theorem check13245 : FifthStrict.CornerKernel.rawCheck f13245 t13245 c13245.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13245 : StrictCut c13245 := physical c13245 f13245 t13245 check13245
theorem check13282 : FifthStrict.CornerKernel.rawCheck f13282 t13282 c13282.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13282 : StrictCut c13282 := physical c13282 f13282 t13282 check13282
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12101
  · exact area12102
  · exact area12105
  · exact area12106
  · exact area12121
  · exact area12616
  · exact area13245
  · exact area13282
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0935
