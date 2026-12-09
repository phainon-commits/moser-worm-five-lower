import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0661
def c21750 : Cut := ⟨21750,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21750 : AnnotatedLeaf := [⟨⟨8334597170801937,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨13309041870203338,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16142920046223206,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24276582382264967,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩,⟨⟨9994452568434486,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t21750 : CornerProof.Search := .done
def c21753 : Cut := ⟨21753,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6458161865649292,-5381801554707744),(2719696793371278,3399620991714097),(-8610882487532389,-6458161865649292),(679924198342819,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f21753 : AnnotatedLeaf := [⟨⟨30061829824366879,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5516130102050279,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨18550474745872513,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7963123492080132,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9966035873558131,[0, 9, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩]
def t21753 : CornerProof.Search := .done
def c21774 : Cut := ⟨21774,[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,7743329952018008)]⟩
def f21774 : AnnotatedLeaf := [⟨⟨1549207720944786,[0, 6, 2, 7, 1, 4, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19867584667958660,[0, 6, 2, 12, 1, 8, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12424247622184591,[0, 6, 2, 12, 1, 9, 3, 4, 11]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨33193205850954241,[0, 6, 2, 7, 1, 9, 8, 4, 11]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5023348175885656,[0, 6, 2, 1, 3, 4, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t21774 : CornerProof.Search := .done
def c21777 : Cut := ⟨21777,[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-372166664566792),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]⟩
def f21777 : AnnotatedLeaf := [⟨⟨18294106417814047,[0, 7, 12, 3, 5, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2559147790111162,[0, 11, 2, 12, 3, 5, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11558441245922283,[0, 11, 7, 12, 1, 4, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21968358229856289,[0, 2, 12, 1, 5, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17677540354224152,[0, 11, 7, 8, 3, 5, 10]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩]
def t21777 : CornerProof.Search := .done
def c21806 : Cut := ⟨21806,[(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-10761591261389947,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]⟩
def f21806 : AnnotatedLeaf := [⟨⟨7566263554330,[0, 9, 2, 3, 5]⟩,.terminal⟩,⟨⟨13469976539176721,[0, 2, 8, 11, 5]⟩,.terminal⟩,⟨⟨4156300114720086,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1359834671073809,[0, 9, 6, 7, 3, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨53063916449402987,[0, 6, 7, 3, 5]⟩,.terminal⟩]
def t21806 : CornerProof.Search := .done
def c21808 : Cut := ⟨21808,[(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-11550485006676586,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]⟩
def f21808 : AnnotatedLeaf := [⟨⟨7566263554330,[0, 9, 2, 3, 5]⟩,.terminal⟩,⟨⟨13469976539176721,[0, 2, 8, 11, 5]⟩,.terminal⟩,⟨⟨4156300114720086,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1359834671073809,[0, 9, 6, 7, 3, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨53063916449402987,[0, 6, 7, 3, 5]⟩,.terminal⟩]
def t21808 : CornerProof.Search := .done
def c21810 : Cut := ⟨21810,[(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-8610882487532389,-4768931541288835),(5439393586742556,10878787173485113),(0,2152720621883097)]⟩
def f21810 : AnnotatedLeaf := [⟨⟨7566263554330,[0, 9, 2, 3, 5]⟩,.terminal⟩,⟨⟨13469976539176721,[0, 2, 8, 11, 5]⟩,.terminal⟩,⟨⟨4156300114720086,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1359834671073809,[0, 9, 6, 7, 3, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨53063916449402987,[0, 6, 7, 3, 5]⟩,.terminal⟩]
def t21810 : CornerProof.Search := .done
def c21862 : Cut := ⟨21862,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-1076360310941549)]⟩
def f21862 : AnnotatedLeaf := [⟨⟨8422437467604399,[4, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15949612507791943,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16446524846811632,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17021760836189193,[4, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14217258379530767,[4, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t21862 : CornerProof.Search := .done
def c21866 : Cut := ⟨21866,[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-10225422953944712,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f21866 : AnnotatedLeaf := [⟨⟨20515757498784772,[2, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8229712883338616,[0, 6, 2, 1, 11, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨17851540006126898,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14050843109533272,[0, 6, 2, 10, 1, 11, 3, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11409740540144376,[2, 1, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩]
def t21866 : CornerProof.Search := .done
def c24705 : Cut := ⟨24705,[(71067360526655314,71331897332953441),(344604553604916212,344857067785495492),(3597886077638097,3886116453789807),(-13842846050250301,-13768465016442098),(-7534522176590841,-7530382963339695),(-14361341137461124,-14278408165199213),(-9106757289762995,-8818526913611285),(-3128784976958787,-2719696793371279),(-2152720621883098,0)]⟩
def f24705 : AnnotatedLeaf := [⟨⟨9370823995937746,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨2927965001534289,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨3981196265941543,[2, 10, 1, 11, 5, 4, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨27616707382151385,[0, 6, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨28160901392362971,[4, 0, 6, 2, 7, 1, 11]⟩,(.rotate 2 .terminal)⟩]
def t24705 : CornerProof.Search := .done
def c24708 : Cut := ⟨24708,[(71067360526655314,71331897332953441),(344604553604916212,344857067785495492),(3597886077638097,3886116453789807),(-13842846050250301,-13768465016442098),(-7534522176590841,-7530382963339695),(-14278408165199213,-14108427115613508),(-9106757289762995,-9014517604135471),(-3128784976958787,-2719696793371279),(-2152720621883098,0)]⟩
def f24708 : AnnotatedLeaf := [⟨⟨2964201468539270,[6, 2, 7, 10, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨1707129646892259,[6, 2, 10, 1, 11, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨3745576220060833,[6, 2, 7, 10, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨22954726171891840,[4, 0, 6, 2, 7, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨40685960530543731,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t24708 : CornerProof.Search := .done
def c25466 : Cut := ⟨25466,[(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3721413381703116,3762589149724788),(-13811964224234046,-13770788456212374),(-7534522176590841,-7499501137323440),(-14073110761309414,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25466 : AnnotatedLeaf := [⟨⟨18564660057341939,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨8959255446317480,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨10038050223073600,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨4621406371690322,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29874221939504593,[4, 0, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t25466 : CornerProof.Search := .done
def c25486 : Cut := ⟨25486,[(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3721413381703116,3762589149724788),(-13770788456212374,-13647261152147355),(-7534522176590841,-7334798065236749),(-14361341137461124,-14073110761309414),(-9106757289762995,-8818526913611285),(-3128784976958787,-2719696793371279),(-2152720621883098,0)]⟩
def f25486 : AnnotatedLeaf := [⟨⟨9370823995937746,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨2927965001534289,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨3981196265941543,[2, 10, 1, 11, 5, 4, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨27616707382151385,[0, 6, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨28160901392362971,[4, 0, 6, 2, 7, 1, 11]⟩,(.rotate 2 .terminal)⟩]
def t25486 : CornerProof.Search := .done
def c25515 : Cut := ⟨25515,[(71232063598742005,71355590902807024),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7534522176590841,-7334798065236749),(-14361341137461124,-14073110761309414),(-9106757289762995,-8818526913611285),(-3128784976958787,-2719696793371279),(-2152720621883098,0)]⟩
def f25515 : AnnotatedLeaf := [⟨⟨4214595492559409,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7447530206395456,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16486596562772685,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨30706836959554878,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨13202034816645505,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t25515 : CornerProof.Search := .done
def c25811 : Cut := ⟨25811,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7803612254326228),(-14958332363542032,-13598483966856393),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f25811 : AnnotatedLeaf := [⟨⟨3923105238991122,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨20684839850730318,[4, 0, 6, 2, 7, 10, 1, 11, 3]⟩,(.rotate 2 .terminal)⟩,⟨⟨15589262871891070,[4, 0, 9, 6, 2, 7, 1, 3]⟩,(.rotate 5 .terminal)⟩,⟨⟨12139152615779562,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨19721233460535862,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t25811 : CornerProof.Search := .done
def c25815 : Cut := ⟨25815,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7803612254326228),(-14958332363542032,-13598483966856393),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f25815 : AnnotatedLeaf := [⟨⟨3923105238991122,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨20684839850730318,[4, 0, 6, 2, 7, 10, 1, 11, 3]⟩,(.rotate 2 .terminal)⟩,⟨⟨15589262871891070,[4, 0, 9, 6, 2, 7, 1, 3]⟩,(.rotate 4 .terminal)⟩,⟨⟨12139152615779562,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨19721233460535862,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t25815 : CornerProof.Search := .done
def c25830 : Cut := ⟨25830,[(73100456770960552,73689976583629588),(345311230270888240,345753370130390018),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-15298294462713442,-14958332363542032),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f25830 : AnnotatedLeaf := [⟨⟨10191438935271761,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26108709040498127,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1748068448368968,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨11951239873159578,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22058137740629499,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25830 : CornerProof.Search := .done
def c25832 : Cut := ⟨25832,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f25832 : AnnotatedLeaf := [⟨⟨10191438935271761,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨26108709040498127,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,.terminal⟩,⟨⟨1748068448368968,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨11951239873159578,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨22058137740629499,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t25832 : CornerProof.Search := .done
def cuts : List Cut := [c21750,c21753,c21774,c21777,c21806,c21808,c21810,c21862,c21866,c24705,c24708,c25466,c25486,c25515,c25811,c25815,c25830,c25832]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21750,t21750,c21750.box),(f21753,t21753,c21753.box),(f21774,t21774,c21774.box),(f21777,t21777,c21777.box),(f21806,t21806,c21806.box),(f21808,t21808,c21808.box),(f21810,t21810,c21810.box),(f21862,t21862,c21862.box),(f21866,t21866,c21866.box),(f24705,t24705,c24705.box),(f24708,t24708,c24708.box),(f25466,t25466,c25466.box),(f25486,t25486,c25486.box),(f25515,t25515,c25515.box),(f25811,t25811,c25811.box),(f25815,t25815,c25815.box),(f25830,t25830,c25830.box),(f25832,t25832,c25832.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21750 : FifthStrict.CornerKernel.rawCheck f21750 t21750 c21750.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21750 : StrictCut c21750 := physical c21750 f21750 t21750 check21750
theorem check21753 : FifthStrict.CornerKernel.rawCheck f21753 t21753 c21753.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21753 : StrictCut c21753 := physical c21753 f21753 t21753 check21753
theorem check21774 : FifthStrict.CornerKernel.rawCheck f21774 t21774 c21774.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21774 : StrictCut c21774 := physical c21774 f21774 t21774 check21774
theorem check21777 : FifthStrict.CornerKernel.rawCheck f21777 t21777 c21777.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21777 : StrictCut c21777 := physical c21777 f21777 t21777 check21777
theorem check21806 : FifthStrict.CornerKernel.rawCheck f21806 t21806 c21806.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21806 : StrictCut c21806 := physical c21806 f21806 t21806 check21806
theorem check21808 : FifthStrict.CornerKernel.rawCheck f21808 t21808 c21808.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21808 : StrictCut c21808 := physical c21808 f21808 t21808 check21808
theorem check21810 : FifthStrict.CornerKernel.rawCheck f21810 t21810 c21810.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21810 : StrictCut c21810 := physical c21810 f21810 t21810 check21810
theorem check21862 : FifthStrict.CornerKernel.rawCheck f21862 t21862 c21862.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21862 : StrictCut c21862 := physical c21862 f21862 t21862 check21862
theorem check21866 : FifthStrict.CornerKernel.rawCheck f21866 t21866 c21866.box = true := check_of_batch batchCheckOK 8 rfl
theorem area21866 : StrictCut c21866 := physical c21866 f21866 t21866 check21866
theorem check24705 : FifthStrict.CornerKernel.rawCheck f24705 t24705 c24705.box = true := check_of_batch batchCheckOK 9 rfl
theorem area24705 : StrictCut c24705 := physical c24705 f24705 t24705 check24705
theorem check24708 : FifthStrict.CornerKernel.rawCheck f24708 t24708 c24708.box = true := check_of_batch batchCheckOK 10 rfl
theorem area24708 : StrictCut c24708 := physical c24708 f24708 t24708 check24708
theorem check25466 : FifthStrict.CornerKernel.rawCheck f25466 t25466 c25466.box = true := check_of_batch batchCheckOK 11 rfl
theorem area25466 : StrictCut c25466 := physical c25466 f25466 t25466 check25466
theorem check25486 : FifthStrict.CornerKernel.rawCheck f25486 t25486 c25486.box = true := check_of_batch batchCheckOK 12 rfl
theorem area25486 : StrictCut c25486 := physical c25486 f25486 t25486 check25486
theorem check25515 : FifthStrict.CornerKernel.rawCheck f25515 t25515 c25515.box = true := check_of_batch batchCheckOK 13 rfl
theorem area25515 : StrictCut c25515 := physical c25515 f25515 t25515 check25515
theorem check25811 : FifthStrict.CornerKernel.rawCheck f25811 t25811 c25811.box = true := check_of_batch batchCheckOK 14 rfl
theorem area25811 : StrictCut c25811 := physical c25811 f25811 t25811 check25811
theorem check25815 : FifthStrict.CornerKernel.rawCheck f25815 t25815 c25815.box = true := check_of_batch batchCheckOK 15 rfl
theorem area25815 : StrictCut c25815 := physical c25815 f25815 t25815 check25815
theorem check25830 : FifthStrict.CornerKernel.rawCheck f25830 t25830 c25830.box = true := check_of_batch batchCheckOK 16 rfl
theorem area25830 : StrictCut c25830 := physical c25830 f25830 t25830 check25830
theorem check25832 : FifthStrict.CornerKernel.rawCheck f25832 t25832 c25832.box = true := check_of_batch batchCheckOK 17 rfl
theorem area25832 : StrictCut c25832 := physical c25832 f25832 t25832 check25832
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21750
  · exact area21753
  · exact area21774
  · exact area21777
  · exact area21806
  · exact area21808
  · exact area21810
  · exact area21862
  · exact area21866
  · exact area24705
  · exact area24708
  · exact area25466
  · exact area25486
  · exact area25515
  · exact area25811
  · exact area25815
  · exact area25830
  · exact area25832
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0661
