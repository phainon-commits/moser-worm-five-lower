import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0625
def c10007 : Cut := ⟨10007,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f10007 : AnnotatedLeaf := [⟨⟨12090902406327049,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨13719791845555332,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨14093079077767008,[7, 0, 8, 3, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨28188409955347702,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨3965410752930843,[7, 0, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩]
def t10007 : CornerProof.Search := .done
def c10011 : Cut := ⟨10011,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10011 : AnnotatedLeaf := [⟨⟨11345806491675761,[4, 7, 0, 9, 8, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3039966641963232,[4, 7, 0, 9, 8, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25742425302023780,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨21808943413126330,[7, 0, 9, 8, 3, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10120452189138831,[7, 0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t10011 : CornerProof.Search := .done
def c10071 : Cut := ⟨10071,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f10071 : AnnotatedLeaf := [⟨⟨6781763873562341,[0, 9, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18963737206862947,[0, 9, 8, 5, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14579526780634945,[7, 0, 9, 2, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨20407591463570711,[0, 8, 2, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11324974713296990,[7, 12, 0, 9, 2, 5, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t10071 : CornerProof.Search := .done
def c10074 : Cut := ⟨10074,[(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(0,679924198342819),(8610882487532388,9671938486076222),(-4759469388399738,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(1123347626861800,2152720621883097)]⟩
def f10074 : AnnotatedLeaf := [⟨⟨380819340458866,[7, 0, 9, 1, 11, 4]⟩,.terminal⟩,⟨⟨15621925554872883,[7, 0, 9, 3, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨17437217757698933,[7, 0, 9, 8, 1, 11, 4]⟩,.terminal⟩,⟨⟨15049138731059078,[7, 0, 9, 2, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨23568492653838173,[0, 9, 2, 1, 11, 4, 7]⟩,.terminal⟩]
def t10074 : CornerProof.Search := .done
def c10079 : Cut := ⟨10079,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,10611356628042660),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,4079545190056917),(0,4305441243766194)]⟩
def f10079 : AnnotatedLeaf := [⟨⟨9795703312559073,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7115051502977998,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨16693089144190011,[0, 9, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11372848986142255,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨27080901092058596,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t10079 : CornerProof.Search := .done
def c10109 : Cut := ⟨10109,[(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(7074237752028440,10611356628042660),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10109 : AnnotatedLeaf := [⟨⟨4761481938986817,[9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨38789508706631258,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8185403003210318,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14051592710633205,[9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨6269607678466334,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10109 : CornerProof.Search := .done
def c10188 : Cut := ⟨10188,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-2719696793371279,0),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10188 : AnnotatedLeaf := [⟨⟨25968716339434775,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7331253396359774,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨2084486187612039,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20229876539970909,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16443261574550436,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t10188 : CornerProof.Search := .done
def c10189 : Cut := ⟨10189,[(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10189 : AnnotatedLeaf := [⟨⟨8508180960477950,[0, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26999555634437149,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9163012993208905,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12032899790121407,[0, 6, 2, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15353944659682522,[0, 6, 2, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t10189 : CornerProof.Search := .done
def c10196 : Cut := ⟨10196,[(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-2152720621883098,-1614540466412324),(-8159090380113836,-6119317785085377),(-3767261088295421,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f10196 : AnnotatedLeaf := [⟨⟨14740079530889951,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12523082526318705,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨21757739502975761,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3609354797296645,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19427337680446872,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t10196 : CornerProof.Search := .done
def c10201 : Cut := ⟨10201,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f10201 : AnnotatedLeaf := [⟨⟨3839301532625966,[2, 7, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4729263115195015,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27558416391454403,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26253073403734166,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9677539594918383,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t10201 : CornerProof.Search := .done
def c10204 : Cut := ⟨10204,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f10204 : AnnotatedLeaf := [⟨⟨3839301532625966,[2, 7, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4729263115195015,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨27558416391454403,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26253073403734166,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9677539594918383,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t10204 : CornerProof.Search := .done
def c10230 : Cut := ⟨10230,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-11003773952647661,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10230 : AnnotatedLeaf := [⟨⟨2268239900148429,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨419922907492945,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15753207301203792,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22457400749142932,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31158823179939835,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t10230 : CornerProof.Search := .done
def c10231 : Cut := ⟨10231,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-10615349653714032,-8610882487532389),(2719696793371278,5439393586742556),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10231 : AnnotatedLeaf := [⟨⟨2268239900148429,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨419922907492945,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15753207301203792,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22457400749142932,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31158823179939835,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t10231 : CornerProof.Search := .done
def c10241 : Cut := ⟨10241,[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f10241 : AnnotatedLeaf := [⟨⟨14324609350782907,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨19526577416568540,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6697315111538462,[0, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2874112686572450,[0, 6, 2, 10, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28634979472465574,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t10241 : CornerProof.Search := .done
def c10243 : Cut := ⟨10243,[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f10243 : AnnotatedLeaf := [⟨⟨21610486999313088,[0, 9, 2, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1445682934329257,[2, 10, 1, 11, 5, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17739327939671824,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13467248641369251,[2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17794847523244514,[0, 2, 7, 10, 3, 5]⟩,.terminal⟩]
def t10243 : CornerProof.Search := .done
def c10317 : Cut := ⟨10317,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f10317 : AnnotatedLeaf := [⟨⟨20391747059113934,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9752724911130396,[2, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8134311927117700,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5243697117652457,[0, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28535113022913446,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t10317 : CornerProof.Search := .done
def c10411 : Cut := ⟨10411,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7938157293193922),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f10411 : AnnotatedLeaf := [⟨⟨7547768524102832,[4, 0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11286419072627898,[4, 0, 9, 6, 2, 1, 11, 3, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨2646852618636832,[0, 9, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6310990354722316,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨44265563467838056,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t10411 : CornerProof.Search := .done
def c10412 : Cut := ⟨10412,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-7938157293193922,-7803612254326228),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f10412 : AnnotatedLeaf := [⟨⟨7547768524102832,[4, 0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11286419072627898,[4, 0, 9, 6, 2, 1, 11, 3, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨2646852618636832,[0, 9, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6310990354722316,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨44265563467838056,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t10412 : CornerProof.Search := .done
def cuts : List Cut := [c10007,c10011,c10071,c10074,c10079,c10109,c10188,c10189,c10196,c10201,c10204,c10230,c10231,c10241,c10243,c10317,c10411,c10412]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10007,t10007,c10007.box),(f10011,t10011,c10011.box),(f10071,t10071,c10071.box),(f10074,t10074,c10074.box),(f10079,t10079,c10079.box),(f10109,t10109,c10109.box),(f10188,t10188,c10188.box),(f10189,t10189,c10189.box),(f10196,t10196,c10196.box),(f10201,t10201,c10201.box),(f10204,t10204,c10204.box),(f10230,t10230,c10230.box),(f10231,t10231,c10231.box),(f10241,t10241,c10241.box),(f10243,t10243,c10243.box),(f10317,t10317,c10317.box),(f10411,t10411,c10411.box),(f10412,t10412,c10412.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10007 : FifthStrict.CornerKernel.rawCheck f10007 t10007 c10007.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10007 : StrictCut c10007 := physical c10007 f10007 t10007 check10007
theorem check10011 : FifthStrict.CornerKernel.rawCheck f10011 t10011 c10011.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10011 : StrictCut c10011 := physical c10011 f10011 t10011 check10011
theorem check10071 : FifthStrict.CornerKernel.rawCheck f10071 t10071 c10071.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10071 : StrictCut c10071 := physical c10071 f10071 t10071 check10071
theorem check10074 : FifthStrict.CornerKernel.rawCheck f10074 t10074 c10074.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10074 : StrictCut c10074 := physical c10074 f10074 t10074 check10074
theorem check10079 : FifthStrict.CornerKernel.rawCheck f10079 t10079 c10079.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10079 : StrictCut c10079 := physical c10079 f10079 t10079 check10079
theorem check10109 : FifthStrict.CornerKernel.rawCheck f10109 t10109 c10109.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10109 : StrictCut c10109 := physical c10109 f10109 t10109 check10109
theorem check10188 : FifthStrict.CornerKernel.rawCheck f10188 t10188 c10188.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10188 : StrictCut c10188 := physical c10188 f10188 t10188 check10188
theorem check10189 : FifthStrict.CornerKernel.rawCheck f10189 t10189 c10189.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10189 : StrictCut c10189 := physical c10189 f10189 t10189 check10189
theorem check10196 : FifthStrict.CornerKernel.rawCheck f10196 t10196 c10196.box = true := check_of_batch batchCheckOK 8 rfl
theorem area10196 : StrictCut c10196 := physical c10196 f10196 t10196 check10196
theorem check10201 : FifthStrict.CornerKernel.rawCheck f10201 t10201 c10201.box = true := check_of_batch batchCheckOK 9 rfl
theorem area10201 : StrictCut c10201 := physical c10201 f10201 t10201 check10201
theorem check10204 : FifthStrict.CornerKernel.rawCheck f10204 t10204 c10204.box = true := check_of_batch batchCheckOK 10 rfl
theorem area10204 : StrictCut c10204 := physical c10204 f10204 t10204 check10204
theorem check10230 : FifthStrict.CornerKernel.rawCheck f10230 t10230 c10230.box = true := check_of_batch batchCheckOK 11 rfl
theorem area10230 : StrictCut c10230 := physical c10230 f10230 t10230 check10230
theorem check10231 : FifthStrict.CornerKernel.rawCheck f10231 t10231 c10231.box = true := check_of_batch batchCheckOK 12 rfl
theorem area10231 : StrictCut c10231 := physical c10231 f10231 t10231 check10231
theorem check10241 : FifthStrict.CornerKernel.rawCheck f10241 t10241 c10241.box = true := check_of_batch batchCheckOK 13 rfl
theorem area10241 : StrictCut c10241 := physical c10241 f10241 t10241 check10241
theorem check10243 : FifthStrict.CornerKernel.rawCheck f10243 t10243 c10243.box = true := check_of_batch batchCheckOK 14 rfl
theorem area10243 : StrictCut c10243 := physical c10243 f10243 t10243 check10243
theorem check10317 : FifthStrict.CornerKernel.rawCheck f10317 t10317 c10317.box = true := check_of_batch batchCheckOK 15 rfl
theorem area10317 : StrictCut c10317 := physical c10317 f10317 t10317 check10317
theorem check10411 : FifthStrict.CornerKernel.rawCheck f10411 t10411 c10411.box = true := check_of_batch batchCheckOK 16 rfl
theorem area10411 : StrictCut c10411 := physical c10411 f10411 t10411 check10411
theorem check10412 : FifthStrict.CornerKernel.rawCheck f10412 t10412 c10412.box = true := check_of_batch batchCheckOK 17 rfl
theorem area10412 : StrictCut c10412 := physical c10412 f10412 t10412 check10412
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10007
  · exact area10011
  · exact area10071
  · exact area10074
  · exact area10079
  · exact area10109
  · exact area10188
  · exact area10189
  · exact area10196
  · exact area10201
  · exact area10204
  · exact area10230
  · exact area10231
  · exact area10241
  · exact area10243
  · exact area10317
  · exact area10411
  · exact area10412
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0625
