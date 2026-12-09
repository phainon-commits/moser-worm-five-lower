import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0568
def c32048 : Cut := ⟨32048,[(68384298269608258,70742377520284405),(343100530973379353,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-12834804975163475,-10763603109415486),(0,5439393586742556),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f32048 : AnnotatedLeaf := [⟨⟨29306688906929687,[0, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1105638896666227,[0, 2, 7, 10, 11, 1, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2881711448094125,[0, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38763554786237895,[0, 6, 2, 7, 10, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32048 : CornerProof.Search := .done
def c32050 : Cut := ⟨32050,[(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-3229080932824647,-1076360310941549)]⟩
def f32050 : AnnotatedLeaf := [⟨⟨11311819795560012,[0, 2, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨39758051721871595,[0, 9, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7081759302183648,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨13905963218312679,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t32050 : CornerProof.Search := .done
def c32074 : Cut := ⟨32074,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-10225422953944712,-9687242798473938),(10878787173485113,11558711371827932),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32074 : AnnotatedLeaf := [⟨⟨9254252688321952,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8409750151316703,[0, 6, 2, 7, 10, 11, 3, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11770642441396120,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨42622948756893159,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t32074 : CornerProof.Search := .done
def c32088 : Cut := ⟨32088,[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,0),(4305441243766194,6458161865649291)]⟩
def f32088 : AnnotatedLeaf := [⟨⟨12374524050821689,[10, 0, 2, 1, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨20982281328443058,[10, 5, 2, 1, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨28001330498884326,[10, 0, 6, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨10699458159778862,[6, 7, 1, 9, 4, 11, 0]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩]
def t32088 : CornerProof.Search := .done
def c32113 : Cut := ⟨32113,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-538497929460481),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f32113 : AnnotatedLeaf := [⟨⟨1376092377514498,[0, 2, 12, 1, 8, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38167057881618531,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27727001285328630,[0, 6, 2, 7, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4787442493466274,[0, 2, 7, 12, 1, 8, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t32113 : CornerProof.Search := .done
def c32115 : Cut := ⟨32115,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def f32115 : AnnotatedLeaf := [⟨⟨1674818877610464,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16236878393047457,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18008517312771796,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36137379454498216,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32115 : CornerProof.Search := .done
def c32120 : Cut := ⟨32120,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,16318180760227669),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,2152720621883097)]⟩
def f32120 : AnnotatedLeaf := [⟨⟨32629446873731460,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3365783844432196,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7794593093510875,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28267770226253404,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32120 : CornerProof.Search := .done
def c32131 : Cut := ⟨32131,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,19037877553598947),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f32131 : AnnotatedLeaf := [⟨⟨31874519276834449,[0, 6, 2, 1, 10]⟩,.terminal⟩,⟨⟨2786197449872189,[2, 7, 1, 10, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5230555979471457,[0, 6, 2, 12, 9, 1, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32166321331749839,[0, 2, 7, 1, 5, 10]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t32131 : CornerProof.Search := .done
def c32133 : Cut := ⟨32133,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]⟩
def f32133 : AnnotatedLeaf := [⟨⟨15723258203813382,[2, 7, 1, 10, 11, 0, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3366711513897840,[2, 7, 1, 8, 10, 11, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18848192638650348,[0, 2, 1, 5, 10]⟩,.terminal⟩,⟨⟨34119431681566364,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32133 : CornerProof.Search := .done
def c32137 : Cut := ⟨32137,[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(3537118876014220,10611356628042660),(-19037877553598949,-16318180760227671),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f32137 : AnnotatedLeaf := [⟨⟨17987350682753531,[4, 0, 9, 2, 1, 11, 7]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13827212208270532,[4, 0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨10111124477705809,[4, 0, 5, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30131906669198063,[4, 0, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t32137 : CornerProof.Search := .done
def c32139 : Cut := ⟨32139,[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-14921219640164752,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-343645548270639)]⟩
def f32139 : AnnotatedLeaf := [⟨⟨5769546932759893,[0, 5, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19320845222690945,[5, 10, 1, 3, 4, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨11499746239795276,[0, 5, 2, 1, 11, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35467455642681820,[0, 9, 5, 2, 10, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t32139 : CornerProof.Search := .done
def c32145 : Cut := ⟨32145,[(16506554754733027,18864634005409174),(0,7074237752028440),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-20279739386238840,-10878787173485114),(5380131980253883,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f32145 : AnnotatedLeaf := [⟨⟨17818901068710314,[4, 9, 5, 6, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2581810912242407,[9, 5, 6, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44606464342351791,[9, 5, 6, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7050417714623422,[2, 1, 11, 4, 8, 12, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩]
def t32145 : CornerProof.Search := .done
def c32150 : Cut := ⟨32150,[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6458161865649292,-4982920978303269),(-21757574346970227,-16318180760227671),(-10317714320388490,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f32150 : AnnotatedLeaf := [⟨⟨13737987108625849,[4, 9, 5, 6, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21597634734782889,[4, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4982693132190921,[2, 10, 1, 7, 4, 8, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31739279062328275,[5, 6, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32150 : CornerProof.Search := .done
def c32154 : Cut := ⟨32154,[(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]⟩
def f32154 : AnnotatedLeaf := [⟨⟨15557458667463558,[0, 8, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨108586326752913,[0, 8, 2, 10, 1, 6, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨24973994353150838,[0, 8, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31417554690560626,[0, 8, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32154 : CornerProof.Search := .done
def c32155 : Cut := ⟨32155,[(56593902016227524,61310060517579817),(82238013867330617,83122293586334172),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f32155 : AnnotatedLeaf := [⟨⟨4434489188928719,[0, 9, 5, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18065295670454734,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10418936865325298,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨39138872313219184,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t32155 : CornerProof.Search := .done
def c32156 : Cut := ⟨32156,[(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8020577309686458,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f32156 : AnnotatedLeaf := [⟨⟨4434489188928719,[0, 9, 5, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18065295670454734,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10418936865325298,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨39138872313219184,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t32156 : CornerProof.Search := .done
def c32158 : Cut := ⟨32158,[(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(1359848396685639,2039772595028458),(-10763603109415486,-8610882487532389),(1359848396685639,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f32158 : AnnotatedLeaf := [⟨⟨7448505729551072,[0, 8, 2, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18232894284312362,[5, 10, 1, 4, 12, 0, 8]⟩,(.rotate 6 .terminal)⟩,⟨⟨33330548528746049,[0, 9, 8, 2, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨13045645495318451,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩]
def t32158 : CornerProof.Search := .done
def c32159 : Cut := ⟨32159,[(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f32159 : AnnotatedLeaf := [⟨⟨25506180805033137,[0, 9, 8, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5024013406570466,[0, 9, 2, 1, 7]⟩,.terminal⟩,⟨⟨26084084654772358,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15443315171551973,[0, 9, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t32159 : CornerProof.Search := .done
def cuts : List Cut := [c32048,c32050,c32074,c32088,c32113,c32115,c32120,c32131,c32133,c32137,c32139,c32145,c32150,c32154,c32155,c32156,c32158,c32159]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32048,t32048,c32048.box),(f32050,t32050,c32050.box),(f32074,t32074,c32074.box),(f32088,t32088,c32088.box),(f32113,t32113,c32113.box),(f32115,t32115,c32115.box),(f32120,t32120,c32120.box),(f32131,t32131,c32131.box),(f32133,t32133,c32133.box),(f32137,t32137,c32137.box),(f32139,t32139,c32139.box),(f32145,t32145,c32145.box),(f32150,t32150,c32150.box),(f32154,t32154,c32154.box),(f32155,t32155,c32155.box),(f32156,t32156,c32156.box),(f32158,t32158,c32158.box),(f32159,t32159,c32159.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32048 : FifthStrict.CornerKernel.rawCheck f32048 t32048 c32048.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32048 : StrictCut c32048 := physical c32048 f32048 t32048 check32048
theorem check32050 : FifthStrict.CornerKernel.rawCheck f32050 t32050 c32050.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32050 : StrictCut c32050 := physical c32050 f32050 t32050 check32050
theorem check32074 : FifthStrict.CornerKernel.rawCheck f32074 t32074 c32074.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32074 : StrictCut c32074 := physical c32074 f32074 t32074 check32074
theorem check32088 : FifthStrict.CornerKernel.rawCheck f32088 t32088 c32088.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32088 : StrictCut c32088 := physical c32088 f32088 t32088 check32088
theorem check32113 : FifthStrict.CornerKernel.rawCheck f32113 t32113 c32113.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32113 : StrictCut c32113 := physical c32113 f32113 t32113 check32113
theorem check32115 : FifthStrict.CornerKernel.rawCheck f32115 t32115 c32115.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32115 : StrictCut c32115 := physical c32115 f32115 t32115 check32115
theorem check32120 : FifthStrict.CornerKernel.rawCheck f32120 t32120 c32120.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32120 : StrictCut c32120 := physical c32120 f32120 t32120 check32120
theorem check32131 : FifthStrict.CornerKernel.rawCheck f32131 t32131 c32131.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32131 : StrictCut c32131 := physical c32131 f32131 t32131 check32131
theorem check32133 : FifthStrict.CornerKernel.rawCheck f32133 t32133 c32133.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32133 : StrictCut c32133 := physical c32133 f32133 t32133 check32133
theorem check32137 : FifthStrict.CornerKernel.rawCheck f32137 t32137 c32137.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32137 : StrictCut c32137 := physical c32137 f32137 t32137 check32137
theorem check32139 : FifthStrict.CornerKernel.rawCheck f32139 t32139 c32139.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32139 : StrictCut c32139 := physical c32139 f32139 t32139 check32139
theorem check32145 : FifthStrict.CornerKernel.rawCheck f32145 t32145 c32145.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32145 : StrictCut c32145 := physical c32145 f32145 t32145 check32145
theorem check32150 : FifthStrict.CornerKernel.rawCheck f32150 t32150 c32150.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32150 : StrictCut c32150 := physical c32150 f32150 t32150 check32150
theorem check32154 : FifthStrict.CornerKernel.rawCheck f32154 t32154 c32154.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32154 : StrictCut c32154 := physical c32154 f32154 t32154 check32154
theorem check32155 : FifthStrict.CornerKernel.rawCheck f32155 t32155 c32155.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32155 : StrictCut c32155 := physical c32155 f32155 t32155 check32155
theorem check32156 : FifthStrict.CornerKernel.rawCheck f32156 t32156 c32156.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32156 : StrictCut c32156 := physical c32156 f32156 t32156 check32156
theorem check32158 : FifthStrict.CornerKernel.rawCheck f32158 t32158 c32158.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32158 : StrictCut c32158 := physical c32158 f32158 t32158 check32158
theorem check32159 : FifthStrict.CornerKernel.rawCheck f32159 t32159 c32159.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32159 : StrictCut c32159 := physical c32159 f32159 t32159 check32159
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32048
  · exact area32050
  · exact area32074
  · exact area32088
  · exact area32113
  · exact area32115
  · exact area32120
  · exact area32131
  · exact area32133
  · exact area32137
  · exact area32139
  · exact area32145
  · exact area32150
  · exact area32154
  · exact area32155
  · exact area32156
  · exact area32158
  · exact area32159
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0568
