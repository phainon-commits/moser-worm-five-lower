import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0049
def c13351 : Cut := ⟨13351,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13351 : AnnotatedLeaf := [⟨⟨28422456047201841,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨25617537385880252,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨18017600604845841,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13351 : CornerProof.Search := (.branch (1,1) .done .done)
def c13457 : Cut := ⟨13457,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f13457 : AnnotatedLeaf := [⟨⟨29733219855663958,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1035991052688115,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41288383129575861,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t13457 : CornerProof.Search := (.branch (0,3) .done .done)
def c15284 : Cut := ⟨15284,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(16318180760227669,17678029156913308),(-7469389317339957,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15284 : AnnotatedLeaf := [⟨⟨7386382564501583,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨42528693159399453,[0, 9, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22142518314026899,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t15284 : CornerProof.Search := (.branch (2,1) .done .done)
def c15353 : Cut := ⟨15353,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f15353 : AnnotatedLeaf := [⟨⟨52129004401989444,[4, 0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨17243622006135141,[4, 0, 6, 2, 7, 1, 3]⟩,(.rotate 1 .terminal)⟩,⟨⟨2684967629803350,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩]
def t15353 : CornerProof.Search := (.branch (0,1) .done .done)
def c15426 : Cut := ⟨15426,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f15426 : AnnotatedLeaf := [⟨⟨28909218713813318,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1092347873445931,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨42056027450668685,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t15426 : CornerProof.Search := (.branch (2,1) .done .done)
def c15489 : Cut := ⟨15489,[(0,9432317002704587),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(10878787173485113,21757574346970226),(4305441243766194,14737416570444686),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f15489 : AnnotatedLeaf := [⟨⟨7217309162470472,[0, 9, 6, 1, 11, 8, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨45300911163569918,[0, 9, 6, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨19539373711887545,[0, 6, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩]
def t15489 : CornerProof.Search := (.branch (2,0) .done .done)
def c15491 : Cut := ⟨15491,[(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,8159090380113834),(-8610882487532389,-2152720621883098),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15491 : AnnotatedLeaf := [⟨⟨27658716743302715,[0, 6, 2, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23932956433659905,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20465920860965315,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩]
def t15491 : CornerProof.Search := (.branch (1,3) .done .done)
def c15623 : Cut := ⟨15623,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def f15623 : AnnotatedLeaf := [⟨⟨29263005143465697,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12450586966224215,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨30344001928238022,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t15623 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c13351,c13457,c15284,c15353,c15426,c15489,c15491,c15623]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13351,t13351,c13351.box),(f13457,t13457,c13457.box),(f15284,t15284,c15284.box),(f15353,t15353,c15353.box),(f15426,t15426,c15426.box),(f15489,t15489,c15489.box),(f15491,t15491,c15491.box),(f15623,t15623,c15623.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13351 : FifthStrict.CornerKernel.rawCheck f13351 t13351 c13351.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13351 : StrictCut c13351 := physical c13351 f13351 t13351 check13351
theorem check13457 : FifthStrict.CornerKernel.rawCheck f13457 t13457 c13457.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13457 : StrictCut c13457 := physical c13457 f13457 t13457 check13457
theorem check15284 : FifthStrict.CornerKernel.rawCheck f15284 t15284 c15284.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15284 : StrictCut c15284 := physical c15284 f15284 t15284 check15284
theorem check15353 : FifthStrict.CornerKernel.rawCheck f15353 t15353 c15353.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15353 : StrictCut c15353 := physical c15353 f15353 t15353 check15353
theorem check15426 : FifthStrict.CornerKernel.rawCheck f15426 t15426 c15426.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15426 : StrictCut c15426 := physical c15426 f15426 t15426 check15426
theorem check15489 : FifthStrict.CornerKernel.rawCheck f15489 t15489 c15489.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15489 : StrictCut c15489 := physical c15489 f15489 t15489 check15489
theorem check15491 : FifthStrict.CornerKernel.rawCheck f15491 t15491 c15491.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15491 : StrictCut c15491 := physical c15491 f15491 t15491 check15491
theorem check15623 : FifthStrict.CornerKernel.rawCheck f15623 t15623 c15623.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15623 : StrictCut c15623 := physical c15623 f15623 t15623 check15623
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13351
  · exact area13457
  · exact area15284
  · exact area15353
  · exact area15426
  · exact area15489
  · exact area15491
  · exact area15623
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0049
