import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0085
def c2697 : Cut := ⟨2697,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f2697 : AnnotatedLeaf := [⟨⟨6009579131411593,[4, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨818423667899322,[4, 6, 2, 10, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3982969243042847,[4, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨61246621995574173,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t2697 : CornerProof.Search := (.branch (0,0) .done .done)
def c2740 : Cut := ⟨2740,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,10611356628042660),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f2740 : AnnotatedLeaf := [⟨⟨11145127461374419,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨48826757721316751,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10350462263093312,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1735246592143453,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2740 : CornerProof.Search := (.branch (1,0) .done .done)
def c2819 : Cut := ⟨2819,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f2819 : AnnotatedLeaf := [⟨⟨8675996179463257,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨316723389986189,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨51027047452134362,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨12037827016344126,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2819 : CornerProof.Search := (.branch (2,1) .done .done)
def c2888 : Cut := ⟨2888,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(0,5439393586742556),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f2888 : AnnotatedLeaf := [⟨⟨27372930776913552,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16182255926520541,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25146830232084337,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3355577102409505,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t2888 : CornerProof.Search := (.branch (2,3) .done .done)
def c2892 : Cut := ⟨2892,[(68384298269608258,69563337894946331),(340447691816368688,341331971535372243),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f2892 : AnnotatedLeaf := [⟨⟨11610873449820823,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22956887035021849,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25954293435527332,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11535540117557930,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t2892 : CornerProof.Search := (.branch (2,1) .done .done)
def c2900 : Cut := ⟨2900,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,14148475504056880),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f2900 : AnnotatedLeaf := [⟨⟨462821098646810,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨85603989371494,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23413998001686718,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨48095170948222912,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2900 : CornerProof.Search := (.branch (0,1) .done .done)
def c2910 : Cut := ⟨2910,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,10611356628042660),(10878787173485113,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f2910 : AnnotatedLeaf := [⟨⟨549129162769649,[0, 9, 6, 2, 7, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨599043674332504,[0, 9, 6, 2, 7, 10, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨60356449140139405,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10552972060686376,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t2910 : CornerProof.Search := (.branch (2,3) .done .done)
def c2949 : Cut := ⟨2949,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f2949 : AnnotatedLeaf := [⟨⟨27146183903162672,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9376333879865856,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35197026411151376,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨338049843748030,[0, 9, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩]
def t2949 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c2697,c2740,c2819,c2888,c2892,c2900,c2910,c2949]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2697,t2697,c2697.box),(f2740,t2740,c2740.box),(f2819,t2819,c2819.box),(f2888,t2888,c2888.box),(f2892,t2892,c2892.box),(f2900,t2900,c2900.box),(f2910,t2910,c2910.box),(f2949,t2949,c2949.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2697 : FifthStrict.CornerKernel.rawCheck f2697 t2697 c2697.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2697 : StrictCut c2697 := physical c2697 f2697 t2697 check2697
theorem check2740 : FifthStrict.CornerKernel.rawCheck f2740 t2740 c2740.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2740 : StrictCut c2740 := physical c2740 f2740 t2740 check2740
theorem check2819 : FifthStrict.CornerKernel.rawCheck f2819 t2819 c2819.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2819 : StrictCut c2819 := physical c2819 f2819 t2819 check2819
theorem check2888 : FifthStrict.CornerKernel.rawCheck f2888 t2888 c2888.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2888 : StrictCut c2888 := physical c2888 f2888 t2888 check2888
theorem check2892 : FifthStrict.CornerKernel.rawCheck f2892 t2892 c2892.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2892 : StrictCut c2892 := physical c2892 f2892 t2892 check2892
theorem check2900 : FifthStrict.CornerKernel.rawCheck f2900 t2900 c2900.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2900 : StrictCut c2900 := physical c2900 f2900 t2900 check2900
theorem check2910 : FifthStrict.CornerKernel.rawCheck f2910 t2910 c2910.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2910 : StrictCut c2910 := physical c2910 f2910 t2910 check2910
theorem check2949 : FifthStrict.CornerKernel.rawCheck f2949 t2949 c2949.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2949 : StrictCut c2949 := physical c2949 f2949 t2949 check2949
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2697
  · exact area2740
  · exact area2819
  · exact area2888
  · exact area2892
  · exact area2900
  · exact area2910
  · exact area2949
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0085
