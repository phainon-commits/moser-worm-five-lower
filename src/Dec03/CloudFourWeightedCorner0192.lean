import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0192
def c7126 : Cut := ⟨7126,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-16518105996037782,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7126 : AnnotatedLeaf := [⟨⟨11064211744179602,[4, 0, 7, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12619482748270231,[9, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10925191604602000,[8, 10, 1, 4, 9]⟩,.terminal⟩,⟨⟨5308495197256642,[9, 8, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7991193079537726,[9, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24149019664081732,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t7126 : CornerProof.Search := (.branch (1,3) .done .done)
def c7278 : Cut := ⟨7278,[(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7278 : AnnotatedLeaf := [⟨⟨11708916609244813,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1650101251008111,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨3818301863871389,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12855889256207643,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32761190958593699,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9263194099002278,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7278 : CornerProof.Search := (.branch (1,3) .done .done)
def c7279 : Cut := ⟨7279,[(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(0,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4843621399236970),(-9518938776799475,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7279 : AnnotatedLeaf := [⟨⟨16606727685389990,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1445120740980573,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8527844324969396,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨924228643471379,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24228958941904548,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20324713701212047,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t7279 : CornerProof.Search := (.branch (1,3) .done .done)
def c7440 : Cut := ⟨7440,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f7440 : AnnotatedLeaf := [⟨⟨32681449686427128,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨22124460126642760,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5957782907838031,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6743579617732920,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨2393257805923361,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨2157063893363733,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t7440 : CornerProof.Search := (.branch (2,1) .done .done)
def c7481 : Cut := ⟨7481,[(4716158501352293,9432317002704587),(122030601222490594,123799160660497704),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f7481 : AnnotatedLeaf := [⟨⟨951395581402776,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23181875631420609,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨35987147729610,[0, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2939166282469891,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14246638494405445,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨30702530900499602,[0, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t7481 : CornerProof.Search := (.branch (2,0) .done .done)
def c7542 : Cut := ⟨7542,[(58951981266903670,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11301783264886261,-10763603109415486),(2039772595028458,2379734694199868),(-2152720621883098,-1076360310941549)]⟩
def f7542 : AnnotatedLeaf := [⟨⟨947845303744527,[0, 9, 6, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3543532635101195,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20660034363585891,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3090137822676050,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19434218604216742,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24381825308603528,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t7542 : CornerProof.Search := (.branch (0,3) .done .done)
def c7549 : Cut := ⟨7549,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11301783264886261,-10763603109415486),(2039772595028458,2379734694199868),(-2152720621883098,-1076360310941549)]⟩
def f7549 : AnnotatedLeaf := [⟨⟨3684901996498641,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6916072887780763,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15888569421405871,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9989464093256834,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21790194243330444,[0, 9, 2, 10, 1, 3, 5, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13788391395655380,[0, 9, 6, 7, 1, 11, 5, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t7549 : CornerProof.Search := (.branch (0,3) .done .done)
def c7901 : Cut := ⟨7901,[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7901 : AnnotatedLeaf := [⟨⟨9797227556642985,[5, 0, 2, 1, 11, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11047175405505384,[5, 9, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12652112902080398,[4, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18233692196284836,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18357842314847159,[5, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1969543662567170,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t7901 : CornerProof.Search := (.branch (0,0) .done .done)
def cuts : List Cut := [c7126,c7278,c7279,c7440,c7481,c7542,c7549,c7901]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7126,t7126,c7126.box),(f7278,t7278,c7278.box),(f7279,t7279,c7279.box),(f7440,t7440,c7440.box),(f7481,t7481,c7481.box),(f7542,t7542,c7542.box),(f7549,t7549,c7549.box),(f7901,t7901,c7901.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7126 : FifthStrict.CornerKernel.rawCheck f7126 t7126 c7126.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7126 : StrictCut c7126 := physical c7126 f7126 t7126 check7126
theorem check7278 : FifthStrict.CornerKernel.rawCheck f7278 t7278 c7278.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7278 : StrictCut c7278 := physical c7278 f7278 t7278 check7278
theorem check7279 : FifthStrict.CornerKernel.rawCheck f7279 t7279 c7279.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7279 : StrictCut c7279 := physical c7279 f7279 t7279 check7279
theorem check7440 : FifthStrict.CornerKernel.rawCheck f7440 t7440 c7440.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7440 : StrictCut c7440 := physical c7440 f7440 t7440 check7440
theorem check7481 : FifthStrict.CornerKernel.rawCheck f7481 t7481 c7481.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7481 : StrictCut c7481 := physical c7481 f7481 t7481 check7481
theorem check7542 : FifthStrict.CornerKernel.rawCheck f7542 t7542 c7542.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7542 : StrictCut c7542 := physical c7542 f7542 t7542 check7542
theorem check7549 : FifthStrict.CornerKernel.rawCheck f7549 t7549 c7549.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7549 : StrictCut c7549 := physical c7549 f7549 t7549 check7549
theorem check7901 : FifthStrict.CornerKernel.rawCheck f7901 t7901 c7901.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7901 : StrictCut c7901 := physical c7901 f7901 t7901 check7901
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7126
  · exact area7278
  · exact area7279
  · exact area7440
  · exact area7481
  · exact area7542
  · exact area7549
  · exact area7901
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0192
