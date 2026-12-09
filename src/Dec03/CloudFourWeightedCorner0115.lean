import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0115
def c20992 : Cut := ⟨20992,[(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,13454503886769356),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f20992 : AnnotatedLeaf := [⟨⟨6227611929972666,[9, 5, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30911057043938212,[4, 12, 0, 10, 1, 6]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨429293420287609,[4, 12, 0, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨34489631643729447,[9, 0, 5, 1, 11, 4, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t20992 : CornerProof.Search := (.branch (1,3) .done .done)
def c21001 : Cut := ⟨21001,[(14148475504056880,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f21001 : AnnotatedLeaf := [⟨⟨1491156248141178,[9, 2, 10, 1, 6, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20692846437549408,[7, 0, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8070058106590798,[7, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨41803533245646550,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t21001 : CornerProof.Search := (.branch (2,0) .done .done)
def c21051 : Cut := ⟨21051,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-8166394498133490,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21051 : AnnotatedLeaf := [⟨⟨24590665365832824,[0, 9, 2, 5, 1, 3, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10564257432834220,[0, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21234996822336484,[0, 2, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15667674416924406,[0, 2, 5, 11, 7]⟩,.terminal⟩]
def t21051 : CornerProof.Search := (.branch (1,0) .done .done)
def c21064 : Cut := ⟨21064,[(61310060517579817,63668139768255964),(84890853024341283,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f21064 : AnnotatedLeaf := [⟨⟨26667347382389933,[0, 8, 5, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨30883100560685505,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨743554315227994,[0, 9, 5, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨13763591779624502,[0, 9, 2, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t21064 : CornerProof.Search := (.branch (0,0) .done .done)
def c21178 : Cut := ⟨21178,[(0,2358079250676146),(120262041784483484,122030601222490594),(1768559438007110,14148475504056880),(-14958332363542032,-14278408165199213),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f21178 : AnnotatedLeaf := [⟨⟨32829911853750827,[4, 7, 12, 0, 2, 3, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9058442949741913,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16135999290739832,[4, 7, 9, 5, 10, 1, 6]⟩,.terminal⟩,⟨⟨14033239943695361,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21178 : CornerProof.Search := (.branch (1,1) .done .done)
def c21206 : Cut := ⟨21206,[(61310060517579817,66026219018932111),(148558992792597245,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-8159090380113836),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f21206 : AnnotatedLeaf := [⟨⟨1162624346711805,[0, 2, 5, 10, 1, 11, 12, 4]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13686475210631887,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31671321153431813,[8, 5, 10, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25537173327152429,[0, 8, 10, 1, 11, 6, 12, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t21206 : CornerProof.Search := (.branch (1,0) .done .done)
def c21438 : Cut := ⟨21438,[(4716158501352293,9432317002704587),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,5439393586742556),(0,4305441243766194)]⟩
def f21438 : AnnotatedLeaf := [⟨⟨16331170510647293,[0, 9, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20882142817950955,[0, 9, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19587038637882756,[0, 9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15257242071446930,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t21438 : CornerProof.Search := (.branch (0,3) .done .done)
def c21536 : Cut := ⟨21536,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f21536 : AnnotatedLeaf := [⟨⟨18262690189767329,[2, 1, 11, 5, 12, 0, 9]⟩,.terminal⟩,⟨⟨10383171521253308,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23507159631200852,[2, 7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19904572695706444,[2, 1, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t21536 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c20992,c21001,c21051,c21064,c21178,c21206,c21438,c21536]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20992,t20992,c20992.box),(f21001,t21001,c21001.box),(f21051,t21051,c21051.box),(f21064,t21064,c21064.box),(f21178,t21178,c21178.box),(f21206,t21206,c21206.box),(f21438,t21438,c21438.box),(f21536,t21536,c21536.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20992 : FifthStrict.CornerKernel.rawCheck f20992 t20992 c20992.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20992 : StrictCut c20992 := physical c20992 f20992 t20992 check20992
theorem check21001 : FifthStrict.CornerKernel.rawCheck f21001 t21001 c21001.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21001 : StrictCut c21001 := physical c21001 f21001 t21001 check21001
theorem check21051 : FifthStrict.CornerKernel.rawCheck f21051 t21051 c21051.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21051 : StrictCut c21051 := physical c21051 f21051 t21051 check21051
theorem check21064 : FifthStrict.CornerKernel.rawCheck f21064 t21064 c21064.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21064 : StrictCut c21064 := physical c21064 f21064 t21064 check21064
theorem check21178 : FifthStrict.CornerKernel.rawCheck f21178 t21178 c21178.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21178 : StrictCut c21178 := physical c21178 f21178 t21178 check21178
theorem check21206 : FifthStrict.CornerKernel.rawCheck f21206 t21206 c21206.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21206 : StrictCut c21206 := physical c21206 f21206 t21206 check21206
theorem check21438 : FifthStrict.CornerKernel.rawCheck f21438 t21438 c21438.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21438 : StrictCut c21438 := physical c21438 f21438 t21438 check21438
theorem check21536 : FifthStrict.CornerKernel.rawCheck f21536 t21536 c21536.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21536 : StrictCut c21536 := physical c21536 f21536 t21536 check21536
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20992
  · exact area21001
  · exact area21051
  · exact area21064
  · exact area21178
  · exact area21206
  · exact area21438
  · exact area21536
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0115
