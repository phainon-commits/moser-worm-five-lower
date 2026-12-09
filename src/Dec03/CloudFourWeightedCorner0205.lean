import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0205
def c20229 : Cut := ⟨20229,[(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,21222713256085320),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f20229 : AnnotatedLeaf := [⟨⟨5801356901794,[0, 2, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22977149149039,[9, 2, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14989997187512,[0, 8, 5, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨34745445178998423,[0, 8, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨28983611867572815,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8284768488118350,[0, 8, 5, 1, 4, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t20229 : CornerProof.Search := (.branch (0,3) .done .done)
def c20394 : Cut := ⟨20394,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,1076360310941548)]⟩
def f20394 : AnnotatedLeaf := [⟨⟨1530617651236709,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33474918983402662,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20275108368510101,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1257145607366160,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1501957463812724,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14017845963599577,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20394 : CornerProof.Search := (.branch (1,3) .done .done)
def c20395 : Cut := ⟨20395,[(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-3229080932824647,0),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f20395 : AnnotatedLeaf := [⟨⟨10966534000621573,[5, 12, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1245506288328041,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨862233891578613,[4, 0, 2, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨14925572480379821,[4, 12, 0, 9, 6, 2, 10, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨16145642798325880,[0, 9, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨27912104578694004,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20395 : CornerProof.Search := (.branch (2,3) .done .done)
def c20496 : Cut := ⟨20496,[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(9518938776799473,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f20496 : AnnotatedLeaf := [⟨⟨6501613963948448,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1988528386668423,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4015298242895933,[0, 6, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28009255176903835,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17903531487928762,[0, 9, 6, 7, 10, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨13639366779582532,[0, 9, 6, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t20496 : CornerProof.Search := (.branch (1,0) .done .done)
def c20593 : Cut := ⟨20593,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f20593 : AnnotatedLeaf := [⟨⟨17995695222377804,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨20362751731820413,[4, 0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8350298223962128,[4, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7230603918237744,[4, 0, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13472474244616407,[4, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4645770696913437,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20593 : CornerProof.Search := (.branch (1,3) .done .done)
def c20596 : Cut := ⟨20596,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-6458161865649292,-2152720621883098)]⟩
def f20596 : AnnotatedLeaf := [⟨⟨12108514074943453,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨37653657213706432,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7604107186346950,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2141320245815168,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨7581848235260664,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4968147081855267,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t20596 : CornerProof.Search := (.branch (1,3) .done .done)
def c20674 : Cut := ⟨20674,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f20674 : AnnotatedLeaf := [⟨⟨12666421437933990,[2, 7, 10, 1, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11431850536774045,[2, 7, 10, 1, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17840209652188834,[6, 2, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1594747758539578,[6, 2, 7, 1, 11, 12, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4982197231828752,[4, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23542167420662733,[4, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20674 : CornerProof.Search := (.branch (0,0) .done .done)
def c20743 : Cut := ⟨20743,[(14148475504056880,18864634005409174),(436834181187756186,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(9231865465464026,13822906262623608),(-10878787173485114,0),(0,8610882487532388)]⟩
def f20743 : AnnotatedLeaf := [⟨⟨25477979382803752,[2, 6, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17082475971382323,[8, 2, 1, 11]⟩,.terminal⟩,⟨⟨1100724207364146,[8, 0, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3374942577432256,[4, 9, 6, 1, 7]⟩,.terminal⟩,⟨⟨15004152583636294,[8, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10017319315309163,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t20743 : CornerProof.Search := (.branch (0,3) .done .done)
def cuts : List Cut := [c20229,c20394,c20395,c20496,c20593,c20596,c20674,c20743]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20229,t20229,c20229.box),(f20394,t20394,c20394.box),(f20395,t20395,c20395.box),(f20496,t20496,c20496.box),(f20593,t20593,c20593.box),(f20596,t20596,c20596.box),(f20674,t20674,c20674.box),(f20743,t20743,c20743.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20229 : FifthStrict.CornerKernel.rawCheck f20229 t20229 c20229.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20229 : StrictCut c20229 := physical c20229 f20229 t20229 check20229
theorem check20394 : FifthStrict.CornerKernel.rawCheck f20394 t20394 c20394.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20394 : StrictCut c20394 := physical c20394 f20394 t20394 check20394
theorem check20395 : FifthStrict.CornerKernel.rawCheck f20395 t20395 c20395.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20395 : StrictCut c20395 := physical c20395 f20395 t20395 check20395
theorem check20496 : FifthStrict.CornerKernel.rawCheck f20496 t20496 c20496.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20496 : StrictCut c20496 := physical c20496 f20496 t20496 check20496
theorem check20593 : FifthStrict.CornerKernel.rawCheck f20593 t20593 c20593.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20593 : StrictCut c20593 := physical c20593 f20593 t20593 check20593
theorem check20596 : FifthStrict.CornerKernel.rawCheck f20596 t20596 c20596.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20596 : StrictCut c20596 := physical c20596 f20596 t20596 check20596
theorem check20674 : FifthStrict.CornerKernel.rawCheck f20674 t20674 c20674.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20674 : StrictCut c20674 := physical c20674 f20674 t20674 check20674
theorem check20743 : FifthStrict.CornerKernel.rawCheck f20743 t20743 c20743.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20743 : StrictCut c20743 := physical c20743 f20743 t20743 check20743
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20229
  · exact area20394
  · exact area20395
  · exact area20496
  · exact area20593
  · exact area20596
  · exact area20674
  · exact area20743
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0205
