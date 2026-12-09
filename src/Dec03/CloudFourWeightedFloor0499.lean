import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0499
def c18463 : Cut := ⟨18463,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f18463 : AnnotatedLeaf := [⟨⟨17568364164115031,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25005349757876884,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨11766611023411838,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17717269092524182,[0, 9, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t18463 : CornerProof.Search := .done
def c18469 : Cut := ⟨18469,[(60720540704910780,61015300611245298),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f18469 : AnnotatedLeaf := [⟨⟨5732033244863076,[0, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2759085278471,[0, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨28390322063588544,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37932479644197844,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t18469 : CornerProof.Search := .done
def c18473 : Cut := ⟨18473,[(61015300611245298,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f18473 : AnnotatedLeaf := [⟨⟨5732033244863076,[0, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2759085278471,[0, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨28390322063588544,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37932479644197844,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t18473 : CornerProof.Search := .done
def c18475 : Cut := ⟨18475,[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f18475 : AnnotatedLeaf := [⟨⟨34681563674556188,[2, 7, 1, 11, 3, 8, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9373692094979545,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨439236143275802,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27563102125116399,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18475 : CornerProof.Search := .done
def c18492 : Cut := ⟨18492,[(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(0,7074237752028440),(0,679924198342819),(-2690900777353873,-2421810699618486),(-5439393586742557,-2719696793371279),(-4305441243766195,-3023417030225353),(0,2719696793371278),(-2688760666810945,0)]⟩
def f18492 : AnnotatedLeaf := [⟨⟨7196569257503359,[0, 2, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20226523936519631,[0, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16880606007129803,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27753894836775141,[0, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩]
def t18492 : CornerProof.Search := .done
def c18498 : Cut := ⟨18498,[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13605127316738719,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18498 : AnnotatedLeaf := [⟨⟨13924617646278369,[0, 7, 10, 11, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26856881958530022,[0, 9, 7, 8, 3, 1, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16098021607896519,[0, 7, 3, 1, 5, 4, 12]⟩,(.cut 1 3 true (.side 3 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15178072825223023,[7, 10, 3, 1, 5, 0, 2]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def t18498 : CornerProof.Search := .done
def c18499 : Cut := ⟨18499,[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13576031901418084,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18499 : AnnotatedLeaf := [⟨⟨13924617646278369,[0, 7, 10, 11, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26856881958530022,[0, 9, 7, 8, 3, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16098021607896519,[0, 7, 3, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15178072825223023,[7, 10, 3, 1, 5, 0, 2]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def t18499 : CornerProof.Search := .done
def c18502 : Cut := ⟨18502,[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13605127316738719,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18502 : AnnotatedLeaf := [⟨⟨13924617646278369,[0, 7, 10, 11, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26856881958530022,[0, 9, 7, 8, 3, 1, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16098021607896519,[0, 7, 3, 1, 5, 4, 12]⟩,(.cut 1 3 true (.side 3 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15178072825223023,[7, 10, 3, 1, 5, 0, 2]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def t18502 : CornerProof.Search := .done
def c18519 : Cut := ⟨18519,[(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18519 : AnnotatedLeaf := [⟨⟨14251358987390870,[2, 10, 1, 11, 5, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨27969511090336275,[0, 9, 7, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨10161223816997371,[0, 7, 1, 11, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨19675500143203418,[0, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t18519 : CornerProof.Search := .done
def c18520 : Cut := ⟨18520,[(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f18520 : AnnotatedLeaf := [⟨⟨1361872170242991,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10762543286322375,[2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11182297938913319,[0, 7, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨48750880642449249,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18520 : CornerProof.Search := .done
def c18521 : Cut := ⟨18521,[(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18521 : AnnotatedLeaf := [⟨⟨25753996670762360,[2, 10, 1, 11, 5, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨2281872762326601,[0, 7, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨15413250077188370,[0, 9, 7, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28608474527650603,[7, 1, 11, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t18521 : CornerProof.Search := .done
def c18561 : Cut := ⟨18561,[(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(10198862975142293,10878787173485113),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f18561 : AnnotatedLeaf := [⟨⟨25290141113295541,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3201751649133880,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22706491579483662,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20859209696014851,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t18561 : CornerProof.Search := .done
def c18563 : Cut := ⟨18563,[(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f18563 : AnnotatedLeaf := [⟨⟨25290141113295541,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3201751649133880,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22706491579483662,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20859209696014851,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18563 : CornerProof.Search := .done
def c18564 : Cut := ⟨18564,[(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f18564 : AnnotatedLeaf := [⟨⟨25290141113295541,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3201751649133880,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22706491579483662,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20859209696014851,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18564 : CornerProof.Search := .done
def c18568 : Cut := ⟨18568,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18568 : AnnotatedLeaf := [⟨⟨11217242485314795,[0, 6, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨21546859423201657,[0, 2, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨24518530309881305,[0, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨14774961819530177,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18568 : CornerProof.Search := .done
def c18570 : Cut := ⟨18570,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18570 : AnnotatedLeaf := [⟨⟨11217242485314795,[0, 6, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨21546859423201657,[0, 2, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨24518530309881305,[0, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14774961819530177,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18570 : CornerProof.Search := .done
def c18578 : Cut := ⟨18578,[(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,17848010206499012),(-6458161865649292,-5381801554707744),(9178976677628063,9348957727213768),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]⟩
def f18578 : AnnotatedLeaf := [⟨⟨27512642237187374,[0, 9, 2, 10, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10993013880360353,[0, 6, 7, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨17928710428898247,[0, 9, 7, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15623227491481961,[0, 6, 7, 1, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t18578 : CornerProof.Search := .done
def c18604 : Cut := ⟨18604,[(66026219018932111,75458536021636699),(325414936593308252,328952055469322472),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f18604 : AnnotatedLeaf := [⟨⟨618406270426435,[0, 6, 2, 7, 1, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨224100774782618,[0, 6, 2, 7, 8, 1, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21600780985511367,[0, 6, 2, 7, 3, 1, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨49614306007207514,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t18604 : CornerProof.Search := .done
def cuts : List Cut := [c18463,c18469,c18473,c18475,c18492,c18498,c18499,c18502,c18519,c18520,c18521,c18561,c18563,c18564,c18568,c18570,c18578,c18604]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18463,t18463,c18463.box),(f18469,t18469,c18469.box),(f18473,t18473,c18473.box),(f18475,t18475,c18475.box),(f18492,t18492,c18492.box),(f18498,t18498,c18498.box),(f18499,t18499,c18499.box),(f18502,t18502,c18502.box),(f18519,t18519,c18519.box),(f18520,t18520,c18520.box),(f18521,t18521,c18521.box),(f18561,t18561,c18561.box),(f18563,t18563,c18563.box),(f18564,t18564,c18564.box),(f18568,t18568,c18568.box),(f18570,t18570,c18570.box),(f18578,t18578,c18578.box),(f18604,t18604,c18604.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18463 : FifthStrict.CornerKernel.rawCheck f18463 t18463 c18463.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18463 : StrictCut c18463 := physical c18463 f18463 t18463 check18463
theorem check18469 : FifthStrict.CornerKernel.rawCheck f18469 t18469 c18469.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18469 : StrictCut c18469 := physical c18469 f18469 t18469 check18469
theorem check18473 : FifthStrict.CornerKernel.rawCheck f18473 t18473 c18473.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18473 : StrictCut c18473 := physical c18473 f18473 t18473 check18473
theorem check18475 : FifthStrict.CornerKernel.rawCheck f18475 t18475 c18475.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18475 : StrictCut c18475 := physical c18475 f18475 t18475 check18475
theorem check18492 : FifthStrict.CornerKernel.rawCheck f18492 t18492 c18492.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18492 : StrictCut c18492 := physical c18492 f18492 t18492 check18492
theorem check18498 : FifthStrict.CornerKernel.rawCheck f18498 t18498 c18498.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18498 : StrictCut c18498 := physical c18498 f18498 t18498 check18498
theorem check18499 : FifthStrict.CornerKernel.rawCheck f18499 t18499 c18499.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18499 : StrictCut c18499 := physical c18499 f18499 t18499 check18499
theorem check18502 : FifthStrict.CornerKernel.rawCheck f18502 t18502 c18502.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18502 : StrictCut c18502 := physical c18502 f18502 t18502 check18502
theorem check18519 : FifthStrict.CornerKernel.rawCheck f18519 t18519 c18519.box = true := check_of_batch batchCheckOK 8 rfl
theorem area18519 : StrictCut c18519 := physical c18519 f18519 t18519 check18519
theorem check18520 : FifthStrict.CornerKernel.rawCheck f18520 t18520 c18520.box = true := check_of_batch batchCheckOK 9 rfl
theorem area18520 : StrictCut c18520 := physical c18520 f18520 t18520 check18520
theorem check18521 : FifthStrict.CornerKernel.rawCheck f18521 t18521 c18521.box = true := check_of_batch batchCheckOK 10 rfl
theorem area18521 : StrictCut c18521 := physical c18521 f18521 t18521 check18521
theorem check18561 : FifthStrict.CornerKernel.rawCheck f18561 t18561 c18561.box = true := check_of_batch batchCheckOK 11 rfl
theorem area18561 : StrictCut c18561 := physical c18561 f18561 t18561 check18561
theorem check18563 : FifthStrict.CornerKernel.rawCheck f18563 t18563 c18563.box = true := check_of_batch batchCheckOK 12 rfl
theorem area18563 : StrictCut c18563 := physical c18563 f18563 t18563 check18563
theorem check18564 : FifthStrict.CornerKernel.rawCheck f18564 t18564 c18564.box = true := check_of_batch batchCheckOK 13 rfl
theorem area18564 : StrictCut c18564 := physical c18564 f18564 t18564 check18564
theorem check18568 : FifthStrict.CornerKernel.rawCheck f18568 t18568 c18568.box = true := check_of_batch batchCheckOK 14 rfl
theorem area18568 : StrictCut c18568 := physical c18568 f18568 t18568 check18568
theorem check18570 : FifthStrict.CornerKernel.rawCheck f18570 t18570 c18570.box = true := check_of_batch batchCheckOK 15 rfl
theorem area18570 : StrictCut c18570 := physical c18570 f18570 t18570 check18570
theorem check18578 : FifthStrict.CornerKernel.rawCheck f18578 t18578 c18578.box = true := check_of_batch batchCheckOK 16 rfl
theorem area18578 : StrictCut c18578 := physical c18578 f18578 t18578 check18578
theorem check18604 : FifthStrict.CornerKernel.rawCheck f18604 t18604 c18604.box = true := check_of_batch batchCheckOK 17 rfl
theorem area18604 : StrictCut c18604 := physical c18604 f18604 t18604 check18604
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18463
  · exact area18469
  · exact area18473
  · exact area18475
  · exact area18492
  · exact area18498
  · exact area18499
  · exact area18502
  · exact area18519
  · exact area18520
  · exact area18521
  · exact area18561
  · exact area18563
  · exact area18564
  · exact area18568
  · exact area18570
  · exact area18578
  · exact area18604
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0499
