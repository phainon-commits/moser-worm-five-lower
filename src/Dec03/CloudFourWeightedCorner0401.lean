import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0401
def c29986 : Cut := ⟨29986,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2690900777353873,-1076360310941549)]⟩
def f29986 : AnnotatedLeaf := [⟨⟨2077835127567150,[2, 7, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18416195544947548,[2, 7, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12850871801021299,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18171730789686652,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20540960774705284,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29986 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done .done))
def c29989 : Cut := ⟨29989,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12578597669342164,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-1076360310941549)]⟩
def f29989 : AnnotatedLeaf := [⟨⟨4086301634333086,[6, 2, 7, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21029421622635453,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25392801423406189,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9497300277626651,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12051769079926555,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩]
def t29989 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) .done .done))
def c30182 : Cut := ⟨30182,[(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(0,7074237752028440),(-5439393586742557,-4079545190056918),(-6996342021120067,-6458161865649292),(-5439393586742557,-1359848396685640),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]⟩
def f30182 : AnnotatedLeaf := [⟨⟨3590722937263852,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23142733225763266,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15214924375850712,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15253112594847805,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14856100904202299,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t30182 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done .done) .done)
def c30214 : Cut := ⟨30214,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30214 : AnnotatedLeaf := [⟨⟨14842318577463534,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6530395778089434,[0, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14283820630990759,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7378664043266334,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29022395008117872,[0, 9, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩]
def t30214 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done .done) .done)
def c30327 : Cut := ⟨30327,[(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30327 : AnnotatedLeaf := [⟨⟨23470625614882929,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15790544071916525,[0, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2981506171805073,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19615660202464997,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10199257976858411,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩]
def t30327 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done .done) .done)
def c30402 : Cut := ⟨30402,[(70742377520284405,75458536021636699),(339563412097365133,360786125353450453),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]⟩
def f30402 : AnnotatedLeaf := [⟨⟨30265392311554806,[0, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨960552517298480,[0, 2, 7, 10, 11, 1, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16009284354172758,[0, 9, 2, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨12875165671438382,[0, 2, 10, 11, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨11947199183463507,[0, 9, 6, 2, 10, 11, 1, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t30402 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done .done) .done)
def c30500 : Cut := ⟨30500,[(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f30500 : AnnotatedLeaf := [⟨⟨2631462197414241,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29754272922914019,[0, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14848068355964515,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17185520797897233,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7638269763737925,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t30500 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done .done) .done)
def c30520 : Cut := ⟨30520,[(60131020892241743,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6119317785085375),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30520 : AnnotatedLeaf := [⟨⟨372237929527295,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨26212401287412992,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5452198293260690,[0, 9, 5, 3, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14475972163724692,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25544784364002264,[0, 9, 5, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t30520 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c29986,c29989,c30182,c30214,c30327,c30402,c30500,c30520]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29986,t29986,c29986.box),(f29989,t29989,c29989.box),(f30182,t30182,c30182.box),(f30214,t30214,c30214.box),(f30327,t30327,c30327.box),(f30402,t30402,c30402.box),(f30500,t30500,c30500.box),(f30520,t30520,c30520.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29986 : FifthStrict.CornerKernel.rawCheck f29986 t29986 c29986.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29986 : StrictCut c29986 := physical c29986 f29986 t29986 check29986
theorem check29989 : FifthStrict.CornerKernel.rawCheck f29989 t29989 c29989.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29989 : StrictCut c29989 := physical c29989 f29989 t29989 check29989
theorem check30182 : FifthStrict.CornerKernel.rawCheck f30182 t30182 c30182.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30182 : StrictCut c30182 := physical c30182 f30182 t30182 check30182
theorem check30214 : FifthStrict.CornerKernel.rawCheck f30214 t30214 c30214.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30214 : StrictCut c30214 := physical c30214 f30214 t30214 check30214
theorem check30327 : FifthStrict.CornerKernel.rawCheck f30327 t30327 c30327.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30327 : StrictCut c30327 := physical c30327 f30327 t30327 check30327
theorem check30402 : FifthStrict.CornerKernel.rawCheck f30402 t30402 c30402.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30402 : StrictCut c30402 := physical c30402 f30402 t30402 check30402
theorem check30500 : FifthStrict.CornerKernel.rawCheck f30500 t30500 c30500.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30500 : StrictCut c30500 := physical c30500 f30500 t30500 check30500
theorem check30520 : FifthStrict.CornerKernel.rawCheck f30520 t30520 c30520.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30520 : StrictCut c30520 := physical c30520 f30520 t30520 check30520
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29986
  · exact area29989
  · exact area30182
  · exact area30214
  · exact area30327
  · exact area30402
  · exact area30500
  · exact area30520
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0401
