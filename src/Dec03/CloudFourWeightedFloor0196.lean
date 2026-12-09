import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0196
def c2674 : Cut := ⟨2674,[(9432317002704587,10611356628042660),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(8610882487532388,10260711719472906),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f2674 : AnnotatedLeaf := [⟨⟨11274012063245272,[0, 2, 1, 3, 11, 5, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6953125774279320,[0, 9, 7, 1, 3, 5, 4, 6]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩,⟨⟨53830456200403343,[0, 9, 2, 7, 1, 3, 5, 4, 6, 12]⟩,(.cut 4 9 true (.side 3 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩]
def t2674 : CornerProof.Search := .done
def c2689 : Cut := ⟨2689,[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-511729253851331),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f2689 : AnnotatedLeaf := [⟨⟨21970330230032325,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3772651428675021,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46314612379220589,[4, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t2689 : CornerProof.Search := .done
def c2702 : Cut := ⟨2702,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16998104958570491),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]⟩
def f2702 : AnnotatedLeaf := [⟨⟨1533665975691842,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨48654626996427480,[6, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21869301065808613,[6, 2, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t2702 : CornerProof.Search := .done
def c2708 : Cut := ⟨2708,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-410468158101712)]⟩
def f2708 : AnnotatedLeaf := [⟨⟨23421691591002148,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5599963342589755,[0, 6, 2, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨43035939104336032,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩]
def t2708 : CornerProof.Search := .done
def c2715 : Cut := ⟨2715,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f2715 : AnnotatedLeaf := [⟨⟨524864200322941,[2, 10, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨39638374330111002,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨31894355507493992,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t2715 : CornerProof.Search := .done
def c2727 : Cut := ⟨2727,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2275347514840902)]⟩
def f2727 : AnnotatedLeaf := [⟨⟨13603009327877161,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.rotate 7 .terminal)⟩,⟨⟨635734968871052,[2, 7, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨57818849741179721,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2727 : CornerProof.Search := .done
def c2745 : Cut := ⟨2745,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-18357953355256130,-17678029156913310),(-8610882487532389,-8341792409797002),(-16318180760227671,-14958332363542032),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f2745 : AnnotatedLeaf := [⟨⟨43435913342281132,[6, 2, 7, 10, 1, 11, 3, 12, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨18390023092261491,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨10231657603385312,[4, 0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t2745 : CornerProof.Search := .done
def c2770 : Cut := ⟨2770,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f2770 : AnnotatedLeaf := [⟨⟨16068227017740935,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5886645201045592,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨50102721819141408,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2770 : CornerProof.Search := .done
def c2782 : Cut := ⟨2782,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f2782 : AnnotatedLeaf := [⟨⟨2272387100647448,[9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨13260545235918367,[9, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨56524661701362120,[6, 2, 7, 1, 5, 12, 9]⟩,.terminal⟩]
def t2782 : CornerProof.Search := .done
def c2786 : Cut := ⟨2786,[(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3721413381703116,3762589149724788),(-13811964224234046,-13770788456212374),(-7534522176590841,-7499501137323440),(-14361341137461124,-14073110761309414),(-9106757289762995,-8818526913611285),(-3128784976958787,-2719696793371279),(-2152720621883098,0)]⟩
def f2786 : AnnotatedLeaf := [⟨⟨3808806902944303,[2, 10, 1, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨4257484320860567,[12, 0, 6, 2, 7, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨63991302814123064,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t2786 : CornerProof.Search := .done
def c2796 : Cut := ⟨2796,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f2796 : AnnotatedLeaf := [⟨⟨15226076873795150,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14697374237495402,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨42134142926637382,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2796 : CornerProof.Search := .done
def c2803 : Cut := ⟨2803,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]⟩
def f2803 : AnnotatedLeaf := [⟨⟨10064895145682137,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨55200046100625357,[4, 0, 6, 2, 7, 10, 1, 8, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6792652791620441,[4, 0, 6, 2, 7, 10, 1, 8]⟩,(.rotate 4 .terminal)⟩]
def t2803 : CornerProof.Search := .done
def c2822 : Cut := ⟨2822,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f2822 : AnnotatedLeaf := [⟨⟨23401159620871009,[6, 2, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨44669554252084550,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3986880164972375,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩]
def t2822 : CornerProof.Search := .done
def c2843 : Cut := ⟨2843,[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(-3707648561323783,0),(-5439393586742557,-2719696793371279),(0,4252404692826459)]⟩
def f2843 : AnnotatedLeaf := [⟨⟨32714526644106328,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8877199140530849,[4, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30465868253290757,[4, 9, 6, 2, 10, 1, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t2843 : CornerProof.Search := .done
def c2852 : Cut := ⟨2852,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2852 : AnnotatedLeaf := [⟨⟨15381534935978892,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20872349830633231,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35803709271315811,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2852 : CornerProof.Search := .done
def c2855 : Cut := ⟨2855,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f2855 : AnnotatedLeaf := [⟨⟨7631058383841798,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9023278546562585,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨55403257107523552,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2855 : CornerProof.Search := .done
def c2856 : Cut := ⟨2856,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f2856 : AnnotatedLeaf := [⟨⟨16667210596040011,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7851137336070784,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47539246105817140,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t2856 : CornerProof.Search := .done
def c2879 : Cut := ⟨2879,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-3059658892542689,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f2879 : AnnotatedLeaf := [⟨⟨18744630671865503,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3277565821721787,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨50035397544340644,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t2879 : CornerProof.Search := .done
def cuts : List Cut := [c2674,c2689,c2702,c2708,c2715,c2727,c2745,c2770,c2782,c2786,c2796,c2803,c2822,c2843,c2852,c2855,c2856,c2879]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2674,t2674,c2674.box),(f2689,t2689,c2689.box),(f2702,t2702,c2702.box),(f2708,t2708,c2708.box),(f2715,t2715,c2715.box),(f2727,t2727,c2727.box),(f2745,t2745,c2745.box),(f2770,t2770,c2770.box),(f2782,t2782,c2782.box),(f2786,t2786,c2786.box),(f2796,t2796,c2796.box),(f2803,t2803,c2803.box),(f2822,t2822,c2822.box),(f2843,t2843,c2843.box),(f2852,t2852,c2852.box),(f2855,t2855,c2855.box),(f2856,t2856,c2856.box),(f2879,t2879,c2879.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2674 : FifthStrict.CornerKernel.rawCheck f2674 t2674 c2674.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2674 : StrictCut c2674 := physical c2674 f2674 t2674 check2674
theorem check2689 : FifthStrict.CornerKernel.rawCheck f2689 t2689 c2689.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2689 : StrictCut c2689 := physical c2689 f2689 t2689 check2689
theorem check2702 : FifthStrict.CornerKernel.rawCheck f2702 t2702 c2702.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2702 : StrictCut c2702 := physical c2702 f2702 t2702 check2702
theorem check2708 : FifthStrict.CornerKernel.rawCheck f2708 t2708 c2708.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2708 : StrictCut c2708 := physical c2708 f2708 t2708 check2708
theorem check2715 : FifthStrict.CornerKernel.rawCheck f2715 t2715 c2715.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2715 : StrictCut c2715 := physical c2715 f2715 t2715 check2715
theorem check2727 : FifthStrict.CornerKernel.rawCheck f2727 t2727 c2727.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2727 : StrictCut c2727 := physical c2727 f2727 t2727 check2727
theorem check2745 : FifthStrict.CornerKernel.rawCheck f2745 t2745 c2745.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2745 : StrictCut c2745 := physical c2745 f2745 t2745 check2745
theorem check2770 : FifthStrict.CornerKernel.rawCheck f2770 t2770 c2770.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2770 : StrictCut c2770 := physical c2770 f2770 t2770 check2770
theorem check2782 : FifthStrict.CornerKernel.rawCheck f2782 t2782 c2782.box = true := check_of_batch batchCheckOK 8 rfl
theorem area2782 : StrictCut c2782 := physical c2782 f2782 t2782 check2782
theorem check2786 : FifthStrict.CornerKernel.rawCheck f2786 t2786 c2786.box = true := check_of_batch batchCheckOK 9 rfl
theorem area2786 : StrictCut c2786 := physical c2786 f2786 t2786 check2786
theorem check2796 : FifthStrict.CornerKernel.rawCheck f2796 t2796 c2796.box = true := check_of_batch batchCheckOK 10 rfl
theorem area2796 : StrictCut c2796 := physical c2796 f2796 t2796 check2796
theorem check2803 : FifthStrict.CornerKernel.rawCheck f2803 t2803 c2803.box = true := check_of_batch batchCheckOK 11 rfl
theorem area2803 : StrictCut c2803 := physical c2803 f2803 t2803 check2803
theorem check2822 : FifthStrict.CornerKernel.rawCheck f2822 t2822 c2822.box = true := check_of_batch batchCheckOK 12 rfl
theorem area2822 : StrictCut c2822 := physical c2822 f2822 t2822 check2822
theorem check2843 : FifthStrict.CornerKernel.rawCheck f2843 t2843 c2843.box = true := check_of_batch batchCheckOK 13 rfl
theorem area2843 : StrictCut c2843 := physical c2843 f2843 t2843 check2843
theorem check2852 : FifthStrict.CornerKernel.rawCheck f2852 t2852 c2852.box = true := check_of_batch batchCheckOK 14 rfl
theorem area2852 : StrictCut c2852 := physical c2852 f2852 t2852 check2852
theorem check2855 : FifthStrict.CornerKernel.rawCheck f2855 t2855 c2855.box = true := check_of_batch batchCheckOK 15 rfl
theorem area2855 : StrictCut c2855 := physical c2855 f2855 t2855 check2855
theorem check2856 : FifthStrict.CornerKernel.rawCheck f2856 t2856 c2856.box = true := check_of_batch batchCheckOK 16 rfl
theorem area2856 : StrictCut c2856 := physical c2856 f2856 t2856 check2856
theorem check2879 : FifthStrict.CornerKernel.rawCheck f2879 t2879 c2879.box = true := check_of_batch batchCheckOK 17 rfl
theorem area2879 : StrictCut c2879 := physical c2879 f2879 t2879 check2879
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2674
  · exact area2689
  · exact area2702
  · exact area2708
  · exact area2715
  · exact area2727
  · exact area2745
  · exact area2770
  · exact area2782
  · exact area2786
  · exact area2796
  · exact area2803
  · exact area2822
  · exact area2843
  · exact area2852
  · exact area2855
  · exact area2856
  · exact area2879
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0196
