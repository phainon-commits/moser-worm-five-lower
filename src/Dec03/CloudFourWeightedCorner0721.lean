import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0721
def c29977 : Cut := ⟨29977,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-12918559768513574,-12238635570170754),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f29977 : AnnotatedLeaf := [⟨⟨14767793587365084,[0, 6, 2, 7, 1, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17688376573699981,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨19992388308914784,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨19609035567948084,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29977 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done)) .done)
def c30065 : Cut := ⟨30065,[(0,4716158501352293),(431528502873734856,433297062311741966),(0,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f30065 : AnnotatedLeaf := [⟨⟨63686299511378255,[8, 12, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5743854221119225,[0, 2, 6, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1986156973234792,[8, 12, 0, 2, 6, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨641283332195662,[8, 12, 0, 2, 6, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t30065 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (0,1) .done (.branch (1,3) .done .done)) .done) .done)
def c30252 : Cut := ⟨30252,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30252 : AnnotatedLeaf := [⟨⟨6003255573131606,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35630458387724254,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6132002894011805,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24291877183060269,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t30252 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done))
def c30275 : Cut := ⟨30275,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,14148475504056880),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f30275 : AnnotatedLeaf := [⟨⟨16516766229191834,[0, 6, 2, 1, 8, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨4144616980496853,[2, 1, 5, 0, 6]⟩,.terminal⟩,⟨⟨36461749452248523,[0, 6, 2, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨14934461375990725,[0, 6, 2, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩]
def t30275 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) (.branch (0,3) .done .done) .done) .done))
def c30313 : Cut := ⟨30313,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,10611356628042660),(4079545190056917,4759469388399736),(-9687242798473938,-9149062643003164),(-1359848396685640,-679924198342820),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30313 : AnnotatedLeaf := [⟨⟨14972256088466776,[0, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1856472541357973,[6, 2, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨4447313783342807,[0, 6, 2, 1, 11, 3, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨50781551624760378,[0, 9, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t30313 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done .done))) .done)
def c30428 : Cut := ⟨30428,[(9432317002704587,14148475504056880),(374934600857507334,389083076361564214),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f30428 : AnnotatedLeaf := [⟨⟨30086687400376032,[0, 9, 2, 1, 3, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7241571011981756,[4, 0, 9, 6, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨31453470438401113,[0, 9, 6, 3, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3275865187169033,[0, 9, 6, 1, 3, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t30428 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) (.branch (2,1) (.branch (0,1) .done .done) .done) .done))
def c30509 : Cut := ⟨30509,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]⟩
def f30509 : AnnotatedLeaf := [⟨⟨37451392411933097,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1177419645427861,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4070110509125546,[5, 10, 3, 1, 4, 12, 0, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29358671471441430,[0, 9, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t30509 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done))
def c30529 : Cut := ⟨30529,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f30529 : AnnotatedLeaf := [⟨⟨28907308971398531,[0, 5, 10, 11, 7, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20105980352494126,[0, 9, 5, 1, 3, 7, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10487150907297243,[0, 9, 2, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨12557153806738035,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30529 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (1,3) .done (.branch (2,0) .done .done)) .done) .done)
def cuts : List Cut := [c29977,c30065,c30252,c30275,c30313,c30428,c30509,c30529]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29977,t29977,c29977.box),(f30065,t30065,c30065.box),(f30252,t30252,c30252.box),(f30275,t30275,c30275.box),(f30313,t30313,c30313.box),(f30428,t30428,c30428.box),(f30509,t30509,c30509.box),(f30529,t30529,c30529.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29977 : FifthStrict.CornerKernel.rawCheck f29977 t29977 c29977.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29977 : StrictCut c29977 := physical c29977 f29977 t29977 check29977
theorem check30065 : FifthStrict.CornerKernel.rawCheck f30065 t30065 c30065.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30065 : StrictCut c30065 := physical c30065 f30065 t30065 check30065
theorem check30252 : FifthStrict.CornerKernel.rawCheck f30252 t30252 c30252.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30252 : StrictCut c30252 := physical c30252 f30252 t30252 check30252
theorem check30275 : FifthStrict.CornerKernel.rawCheck f30275 t30275 c30275.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30275 : StrictCut c30275 := physical c30275 f30275 t30275 check30275
theorem check30313 : FifthStrict.CornerKernel.rawCheck f30313 t30313 c30313.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30313 : StrictCut c30313 := physical c30313 f30313 t30313 check30313
theorem check30428 : FifthStrict.CornerKernel.rawCheck f30428 t30428 c30428.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30428 : StrictCut c30428 := physical c30428 f30428 t30428 check30428
theorem check30509 : FifthStrict.CornerKernel.rawCheck f30509 t30509 c30509.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30509 : StrictCut c30509 := physical c30509 f30509 t30509 check30509
theorem check30529 : FifthStrict.CornerKernel.rawCheck f30529 t30529 c30529.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30529 : StrictCut c30529 := physical c30529 f30529 t30529 check30529
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29977
  · exact area30065
  · exact area30252
  · exact area30275
  · exact area30313
  · exact area30428
  · exact area30509
  · exact area30529
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0721
