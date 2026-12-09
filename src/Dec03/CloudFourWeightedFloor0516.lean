import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0516
def c21072 : Cut := ⟨21072,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f21072 : AnnotatedLeaf := [⟨⟨4514886584785408,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8623963174635687,[0, 8, 2, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨55152208449895411,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨3766535828611428,[0, 8, 5, 10, 3, 7, 12]⟩,.terminal⟩]
def t21072 : CornerProof.Search := .done
def c21073 : Cut := ⟨21073,[(61310060517579817,63668139768255964),(88427971900355503,90196531338362613),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f21073 : AnnotatedLeaf := [⟨⟨28325073955854472,[0, 8, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6658557781663658,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19997280391024001,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17076681909385803,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t21073 : CornerProof.Search := .done
def c21091 : Cut := ⟨21091,[(66026219018932111,70742377520284405),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8563942009048261,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]⟩
def f21091 : AnnotatedLeaf := [⟨⟨22586555555846571,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7663012043350553,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16887151142518001,[0, 8, 5, 10, 1, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨24920875296212809,[0, 9, 5, 1, 11, 7, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t21091 : CornerProof.Search := .done
def c21097 : Cut := ⟨21097,[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(1676893343685222,5439393586742556),(-6507247498707928,-4305441243766195),(0,3759086154251817),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21097 : AnnotatedLeaf := [⟨⟨24590665365832824,[0, 9, 2, 5, 1, 3, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10564257432834220,[0, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21234996822336484,[0, 2, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15667674416924406,[0, 2, 5, 11, 7]⟩,.terminal⟩]
def t21097 : CornerProof.Search := .done
def c21098 : Cut := ⟨21098,[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(2849841094827090,5439393586742556),(-5822719090322063,-4305441243766195),(0,2586724951925418),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21098 : AnnotatedLeaf := [⟨⟨24590665365832824,[0, 9, 2, 5, 1, 3, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10564257432834220,[0, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21234996822336484,[0, 2, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15667674416924406,[0, 2, 5, 11, 7]⟩,.terminal⟩]
def t21098 : CornerProof.Search := .done
def c21177 : Cut := ⟨21177,[(0,2358079250676146),(120262041784483484,122030601222490594),(1768559438007110,14148475504056880),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f21177 : AnnotatedLeaf := [⟨⟨32829911853750827,[4, 7, 12, 0, 2, 3, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9058442949741913,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16135999290739832,[4, 7, 9, 5, 10, 1, 6]⟩,.terminal⟩,⟨⟨14033239943695361,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21177 : CornerProof.Search := .done
def c21181 : Cut := ⟨21181,[(0,4716158501352293),(113187804032455044,134410517288540364),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-13598483966856393),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]⟩
def f21181 : AnnotatedLeaf := [⟨⟨353428447525199,[4, 0, 2, 3, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨966038621260006,[2, 3, 1, 11, 6, 7]⟩,.terminal⟩,⟨⟨36083212031677649,[2, 3, 10, 1, 11, 4, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨34654914937465081,[2, 3, 10, 1, 4, 12, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t21181 : CornerProof.Search := .done
def c21185 : Cut := ⟨21185,[(2358079250676146,3537118876014219),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(9149062643003162,9687242798473936),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f21185 : AnnotatedLeaf := [⟨⟨17245617768073587,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨1856921964571987,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨43327525779102842,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨9627528526179517,[4, 7, 12, 9, 1, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t21185 : CornerProof.Search := .done
def c21210 : Cut := ⟨21210,[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(-12719038685734021,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-9100005832982141),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f21210 : AnnotatedLeaf := [⟨⟨22845827210192809,[4, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14239433685989808,[4, 8, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18362884833225382,[4, 9, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16609448308519934,[4, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t21210 : CornerProof.Search := .done
def c21217 : Cut := ⟨21217,[(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f21217 : AnnotatedLeaf := [⟨⟨17589436542800294,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15895492642983441,[2, 10, 1, 6, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨28485183047502986,[0, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10087481804641213,[0, 8, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t21217 : CornerProof.Search := .done
def c21236 : Cut := ⟨21236,[(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-2719696793371279,0),(9687242798473936,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f21236 : AnnotatedLeaf := [⟨⟨20902078560147865,[0, 9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23020253330297298,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨1086595659829071,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨27048666487653699,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t21236 : CornerProof.Search := .done
def c21244 : Cut := ⟨21244,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(0,679924198342819),(9149062643003162,9418152720738549),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f21244 : AnnotatedLeaf := [⟨⟨5749042512010332,[4, 7, 12, 0, 2, 10, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨7126090084992353,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13741727776189274,[4, 7, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨45440733664735975,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t21244 : CornerProof.Search := .done
def c21245 : Cut := ⟨21245,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(0,679924198342819),(9418152720738549,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f21245 : AnnotatedLeaf := [⟨⟨5749042512010332,[4, 7, 12, 0, 2, 10, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨7126090084992353,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13741727776189274,[4, 7, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨45440733664735975,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t21245 : CornerProof.Search := .done
def c21246 : Cut := ⟨21246,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(679924198342819,1359848396685639),(9418152720738549,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f21246 : AnnotatedLeaf := [⟨⟨5749042512010332,[4, 7, 12, 0, 2, 10, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨7126090084992353,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13741727776189274,[4, 7, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨45440733664735975,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t21246 : CornerProof.Search := .done
def c21273 : Cut := ⟨21273,[(0,4716158501352293),(123799160660497704,125567720098504814),(12379916066049770,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,2152720621883097)]⟩
def f21273 : AnnotatedLeaf := [⟨⟨38956274013370112,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5143832724635605,[9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2174140320345763,[9, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨25783346979576454,[9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t21273 : CornerProof.Search := .done
def c21277 : Cut := ⟨21277,[(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f21277 : AnnotatedLeaf := [⟨⟨38956274013370112,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5143832724635605,[9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2174140320345763,[9, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨25783346979576454,[9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t21277 : CornerProof.Search := .done
def c21290 : Cut := ⟨21290,[(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]⟩
def f21290 : AnnotatedLeaf := [⟨⟨2640194785178103,[0, 2, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨37809878293753442,[0, 8, 10, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨21373919035782809,[0, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10233601923213580,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t21290 : CornerProof.Search := .done
def c21295 : Cut := ⟨21295,[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,0),(9149062643003162,9687242798473936),(0,1359848396685639),(10225422953944710,10763603109415485),(-4079545190056918,0),(2152720621883097,4305441243766194)]⟩
def f21295 : AnnotatedLeaf := [⟨⟨37286804724642343,[0, 9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨429826574855189,[0, 9, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7630787159057839,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨26710175579372563,[0, 9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t21295 : CornerProof.Search := .done
def cuts : List Cut := [c21072,c21073,c21091,c21097,c21098,c21177,c21181,c21185,c21210,c21217,c21236,c21244,c21245,c21246,c21273,c21277,c21290,c21295]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21072,t21072,c21072.box),(f21073,t21073,c21073.box),(f21091,t21091,c21091.box),(f21097,t21097,c21097.box),(f21098,t21098,c21098.box),(f21177,t21177,c21177.box),(f21181,t21181,c21181.box),(f21185,t21185,c21185.box),(f21210,t21210,c21210.box),(f21217,t21217,c21217.box),(f21236,t21236,c21236.box),(f21244,t21244,c21244.box),(f21245,t21245,c21245.box),(f21246,t21246,c21246.box),(f21273,t21273,c21273.box),(f21277,t21277,c21277.box),(f21290,t21290,c21290.box),(f21295,t21295,c21295.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21072 : FifthStrict.CornerKernel.rawCheck f21072 t21072 c21072.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21072 : StrictCut c21072 := physical c21072 f21072 t21072 check21072
theorem check21073 : FifthStrict.CornerKernel.rawCheck f21073 t21073 c21073.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21073 : StrictCut c21073 := physical c21073 f21073 t21073 check21073
theorem check21091 : FifthStrict.CornerKernel.rawCheck f21091 t21091 c21091.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21091 : StrictCut c21091 := physical c21091 f21091 t21091 check21091
theorem check21097 : FifthStrict.CornerKernel.rawCheck f21097 t21097 c21097.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21097 : StrictCut c21097 := physical c21097 f21097 t21097 check21097
theorem check21098 : FifthStrict.CornerKernel.rawCheck f21098 t21098 c21098.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21098 : StrictCut c21098 := physical c21098 f21098 t21098 check21098
theorem check21177 : FifthStrict.CornerKernel.rawCheck f21177 t21177 c21177.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21177 : StrictCut c21177 := physical c21177 f21177 t21177 check21177
theorem check21181 : FifthStrict.CornerKernel.rawCheck f21181 t21181 c21181.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21181 : StrictCut c21181 := physical c21181 f21181 t21181 check21181
theorem check21185 : FifthStrict.CornerKernel.rawCheck f21185 t21185 c21185.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21185 : StrictCut c21185 := physical c21185 f21185 t21185 check21185
theorem check21210 : FifthStrict.CornerKernel.rawCheck f21210 t21210 c21210.box = true := check_of_batch batchCheckOK 8 rfl
theorem area21210 : StrictCut c21210 := physical c21210 f21210 t21210 check21210
theorem check21217 : FifthStrict.CornerKernel.rawCheck f21217 t21217 c21217.box = true := check_of_batch batchCheckOK 9 rfl
theorem area21217 : StrictCut c21217 := physical c21217 f21217 t21217 check21217
theorem check21236 : FifthStrict.CornerKernel.rawCheck f21236 t21236 c21236.box = true := check_of_batch batchCheckOK 10 rfl
theorem area21236 : StrictCut c21236 := physical c21236 f21236 t21236 check21236
theorem check21244 : FifthStrict.CornerKernel.rawCheck f21244 t21244 c21244.box = true := check_of_batch batchCheckOK 11 rfl
theorem area21244 : StrictCut c21244 := physical c21244 f21244 t21244 check21244
theorem check21245 : FifthStrict.CornerKernel.rawCheck f21245 t21245 c21245.box = true := check_of_batch batchCheckOK 12 rfl
theorem area21245 : StrictCut c21245 := physical c21245 f21245 t21245 check21245
theorem check21246 : FifthStrict.CornerKernel.rawCheck f21246 t21246 c21246.box = true := check_of_batch batchCheckOK 13 rfl
theorem area21246 : StrictCut c21246 := physical c21246 f21246 t21246 check21246
theorem check21273 : FifthStrict.CornerKernel.rawCheck f21273 t21273 c21273.box = true := check_of_batch batchCheckOK 14 rfl
theorem area21273 : StrictCut c21273 := physical c21273 f21273 t21273 check21273
theorem check21277 : FifthStrict.CornerKernel.rawCheck f21277 t21277 c21277.box = true := check_of_batch batchCheckOK 15 rfl
theorem area21277 : StrictCut c21277 := physical c21277 f21277 t21277 check21277
theorem check21290 : FifthStrict.CornerKernel.rawCheck f21290 t21290 c21290.box = true := check_of_batch batchCheckOK 16 rfl
theorem area21290 : StrictCut c21290 := physical c21290 f21290 t21290 check21290
theorem check21295 : FifthStrict.CornerKernel.rawCheck f21295 t21295 c21295.box = true := check_of_batch batchCheckOK 17 rfl
theorem area21295 : StrictCut c21295 := physical c21295 f21295 t21295 check21295
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21072
  · exact area21073
  · exact area21091
  · exact area21097
  · exact area21098
  · exact area21177
  · exact area21181
  · exact area21185
  · exact area21210
  · exact area21217
  · exact area21236
  · exact area21244
  · exact area21245
  · exact area21246
  · exact area21273
  · exact area21277
  · exact area21290
  · exact area21295
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0516
