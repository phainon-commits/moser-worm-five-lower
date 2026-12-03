import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0596
def c2638 : Cut := ⟨2638,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]⟩
def f2638 : AnnotatedLeaf := [⟨⟨28206526243295154,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4910321871446146,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨29629272885154169,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨3897475573847825,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5413997464184641,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2638 : CornerProof.Search := .done
theorem check2638 : FifthStrict.CornerKernel.rawCheck f2638 t2638 c2638.box = true := by decide +kernel
theorem area2638 : StrictCut c2638 := physical c2638 f2638 t2638 check2638
def c2639 : Cut := ⟨2639,[(62489100142917890,63668139768255964),(334257733783343802,337794852659358022),(5305678314021330,6189958033024885),(4079545190056917,4759469388399736),(-4036351166030808,-3767261088295421),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(0,679924198342819),(-1076360310941549,-807270233206162)]⟩
def f2639 : AnnotatedLeaf := [⟨⟨14124568332543745,[0, 2, 7, 10, 1, 11, 8, 4, 5]⟩,.terminal⟩,⟨⟨17257146423916050,[0, 9, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨22135845320694192,[0, 9, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5990353378679092,[0, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12549680582094854,[0, 9, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t2639 : CornerProof.Search := .done
theorem check2639 : FifthStrict.CornerKernel.rawCheck f2639 t2639 c2639.box = true := by decide +kernel
theorem area2639 : StrictCut c2639 := physical c2639 f2639 t2639 check2639
def c2665 : Cut := ⟨2665,[(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6054526749046212,-5919981710178518),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f2665 : AnnotatedLeaf := [⟨⟨17824284834024573,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13788507394593274,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27659240214064160,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10694857271704683,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩,⟨⟨2090704323541244,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t2665 : CornerProof.Search := .done
theorem check2665 : FifthStrict.CornerKernel.rawCheck f2665 t2665 c2665.box = true := by decide +kernel
theorem area2665 : StrictCut c2665 := physical c2665 f2665 t2665 check2665
def c2666 : Cut := ⟨2666,[(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2666 : AnnotatedLeaf := [⟨⟨6953122524734462,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25259608365146632,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7936988699162610,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8490536793886635,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23417337654997594,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2666 : CornerProof.Search := .done
theorem check2666 : FifthStrict.CornerKernel.rawCheck f2666 t2666 c2666.box = true := by decide +kernel
theorem area2666 : StrictCut c2666 := physical c2666 f2666 t2666 check2666
def c2691 : Cut := ⟨2691,[(64847179393594037,66026219018932111),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f2691 : AnnotatedLeaf := [⟨⟨13347148808234355,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨833340022210737,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7052587873183062,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨40537076715009633,[2, 7, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10287440619290146,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t2691 : CornerProof.Search := .done
theorem check2691 : FifthStrict.CornerKernel.rawCheck f2691 t2691 c2691.box = true := by decide +kernel
theorem area2691 : StrictCut c2691 := physical c2691 f2691 t2691 check2691
def c2710 : Cut := ⟨2710,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-10225422953944712),(-4079545190056918,-289111640526795),(-3229080932824647,-1462857069234663)]⟩
def f2710 : AnnotatedLeaf := [⟨⟨17998950280070024,[0, 9, 6, 2, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3431133161264435,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨29303125485486197,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6208310078449810,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15116075032657467,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t2710 : CornerProof.Search := .done
theorem check2710 : FifthStrict.CornerKernel.rawCheck f2710 t2710 c2710.box = true := by decide +kernel
theorem area2710 : StrictCut c2710 := physical c2710 f2710 t2710 check2710
def c2712 : Cut := ⟨2712,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9070417543718287),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f2712 : AnnotatedLeaf := [⟨⟨8638810281599232,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4640840881263103,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4316355375189554,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32817299868466833,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21644287631409211,[6, 2, 7, 10, 1, 11, 5, 12, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t2712 : CornerProof.Search := .done
theorem check2712 : FifthStrict.CornerKernel.rawCheck f2712 t2712 c2712.box = true := by decide +kernel
theorem area2712 : StrictCut c2712 := physical c2712 f2712 t2712 check2712
def c2726 : Cut := ⟨2726,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f2726 : AnnotatedLeaf := [⟨⟨27825498224043953,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15039398850188159,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3819971794794916,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12536516439747978,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12836208729152927,[4, 0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t2726 : CornerProof.Search := .done
theorem check2726 : FifthStrict.CornerKernel.rawCheck f2726 t2726 c2726.box = true := by decide +kernel
theorem area2726 : StrictCut c2726 := physical c2726 f2726 t2726 check2726
def c2729 : Cut := ⟨2729,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-17678029156913310,-16998104958570491),(-9149062643003164,-8610882487532389),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f2729 : AnnotatedLeaf := [⟨⟨4863976305322372,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24121430156631751,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7964874275444222,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18708907705984544,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16398405594545044,[0, 9, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t2729 : CornerProof.Search := .done
theorem check2729 : FifthStrict.CornerKernel.rawCheck f2729 t2729 c2729.box = true := by decide +kernel
theorem area2729 : StrictCut c2729 := physical c2729 f2729 t2729 check2729
def c2732 : Cut := ⟨2732,[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(3537118876014220,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f2732 : AnnotatedLeaf := [⟨⟨1243019941048248,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2729449785994862,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3387099125879862,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4570417693002726,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨60127607492002236,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2732 : CornerProof.Search := .done
theorem check2732 : FifthStrict.CornerKernel.rawCheck f2732 t2732 c2732.box = true := by decide +kernel
theorem area2732 : StrictCut c2732 := physical c2732 f2732 t2732 check2732
def c2736 : Cut := ⟨2736,[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f2736 : AnnotatedLeaf := [⟨⟨21004409155712604,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16040078743476413,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨17063200238834883,[0, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10133766136807797,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨7816139763096236,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2736 : CornerProof.Search := .done
theorem check2736 : FifthStrict.CornerKernel.rawCheck f2736 t2736 c2736.box = true := by decide +kernel
theorem area2736 : StrictCut c2736 := physical c2736 f2736 t2736 check2736
def c2743 : Cut := ⟨2743,[(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-10733036278024597,-8610882487532389),(-13938446066027803,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f2743 : AnnotatedLeaf := [⟨⟨1937868799583216,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27522221285508400,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1797320318297050,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨29813096419230941,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10987087215308327,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t2743 : CornerProof.Search := .done
theorem check2743 : FifthStrict.CornerKernel.rawCheck f2743 t2743 c2743.box = true := by decide +kernel
theorem area2743 : StrictCut c2743 := physical c2743 f2743 t2743 check2743
def c2755 : Cut := ⟨2755,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f2755 : AnnotatedLeaf := [⟨⟨6874952638407314,[2, 7, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19285450133605249,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨8886989813118575,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8223421086004466,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28786780366792329,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2755 : CornerProof.Search := .done
theorem check2755 : FifthStrict.CornerKernel.rawCheck f2755 t2755 c2755.box = true := by decide +kernel
theorem area2755 : StrictCut c2755 := physical c2755 f2755 t2755 check2755
def c2756 : Cut := ⟨2756,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f2756 : AnnotatedLeaf := [⟨⟨13599407659554956,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16064101344130192,[2, 7, 1, 11, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9731679482006348,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24991941255786365,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7670464296450073,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩]
def t2756 : CornerProof.Search := .done
theorem check2756 : FifthStrict.CornerKernel.rawCheck f2756 t2756 c2756.box = true := by decide +kernel
theorem area2756 : StrictCut c2756 := physical c2756 f2756 t2756 check2756
def c2757 : Cut := ⟨2757,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-8610882487532389,-8072702332061615),(-12578597669342164,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-679924198342820),(-3229080932824647,-1076360310941549)]⟩
def f2757 : AnnotatedLeaf := [⟨⟨7583759418827332,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21661187947457272,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16606853137661210,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5781558999974063,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20424234534008057,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t2757 : CornerProof.Search := .done
theorem check2757 : FifthStrict.CornerKernel.rawCheck f2757 t2757 c2757.box = true := by decide +kernel
theorem area2757 : StrictCut c2757 := physical c2757 f2757 t2757 check2757
def c2759 : Cut := ⟨2759,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f2759 : AnnotatedLeaf := [⟨⟨1844849147036497,[4, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨53278531581500130,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨580729011828666,[4, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨255067741993200,[4, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16098416555569441,[4, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t2759 : CornerProof.Search := .done
theorem check2759 : FifthStrict.CornerKernel.rawCheck f2759 t2759 c2759.box = true := by decide +kernel
theorem area2759 : StrictCut c2759 := physical c2759 f2759 t2759 check2759
def c2766 : Cut := ⟨2766,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f2766 : AnnotatedLeaf := [⟨⟨1964482407249996,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨32628360389328556,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13959876075559474,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19264002570313280,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4240872595476628,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t2766 : CornerProof.Search := .done
theorem check2766 : FifthStrict.CornerKernel.rawCheck f2766 t2766 c2766.box = true := by decide +kernel
theorem area2766 : StrictCut c2766 := physical c2766 f2766 t2766 check2766
def c2768 : Cut := ⟨2768,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f2768 : AnnotatedLeaf := [⟨⟨4305751023668714,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13717153326351599,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4538196788649311,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9288466138408532,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40208026760849778,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩]
def t2768 : CornerProof.Search := .done
theorem check2768 : FifthStrict.CornerKernel.rawCheck f2768 t2768 c2768.box = true := by decide +kernel
theorem area2768 : StrictCut c2768 := physical c2768 f2768 t2768 check2768
def cuts : List Cut := [c2638,c2639,c2665,c2666,c2691,c2710,c2712,c2726,c2729,c2732,c2736,c2743,c2755,c2756,c2757,c2759,c2766,c2768]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2638
  · exact area2639
  · exact area2665
  · exact area2666
  · exact area2691
  · exact area2710
  · exact area2712
  · exact area2726
  · exact area2729
  · exact area2732
  · exact area2736
  · exact area2743
  · exact area2755
  · exact area2756
  · exact area2757
  · exact area2759
  · exact area2766
  · exact area2768
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0596
