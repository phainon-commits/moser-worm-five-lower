import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0592
def c34676 : Cut := ⟨34676,[(61310060517579817,61899580330248853),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(-4305441243766195,-4036351166030808),(-339962099171410,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]⟩
def f34676 : AnnotatedLeaf := [⟨⟨35067416849100919,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6909383421038252,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23256216082095253,[0, 2, 1, 11, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6824577685693510,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t34676 : CornerProof.Search := .done
def c34704 : Cut := ⟨34704,[(61310060517579817,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5112711476972357,-4843621399236970),(-3399620991714099,-2719696793371279),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f34704 : AnnotatedLeaf := [⟨⟨36113916276900369,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨19549585190172068,[0, 6, 2, 7, 10, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨5284800648032833,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11109291922822664,[2, 7, 10, 1, 3, 5, 12, 0, 6]⟩,(.rotate 8 .terminal)⟩]
def t34704 : CornerProof.Search := .done
def c34707 : Cut := ⟨34707,[(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6727251943384680,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6861796982252374),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f34707 : AnnotatedLeaf := [⟨⟨12118116337927875,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4602372795173140,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10282546477785636,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨45054558427041282,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t34707 : CornerProof.Search := .done
def c34720 : Cut := ⟨34720,[(63668139768255964,64257659580925000),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f34720 : AnnotatedLeaf := [⟨⟨14477874988610452,[7, 1, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨24533591067611173,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25683270629004659,[0, 9, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7362857352701651,[0, 9, 6, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t34720 : CornerProof.Search := .done
def c34723 : Cut := ⟨34723,[(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,679924198342819),(-6458161865649292,-5381801554707744),(-169981049585705,0),(-2152720621883098,-1076360310941549)]⟩
def f34723 : AnnotatedLeaf := [⟨⟨8633895737513063,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10104139214539772,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10767264643998928,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42552294441876171,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34723 : CornerProof.Search := .done
def c34729 : Cut := ⟨34729,[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1614540466412324)]⟩
def f34729 : AnnotatedLeaf := [⟨⟨34160531315592965,[0, 2, 7, 10, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26247685297139980,[0, 9, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨777923769227898,[0, 2, 7, 8, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10871453655967091,[0, 6, 2, 7, 8, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34729 : CornerProof.Search := .done
def c34761 : Cut := ⟨34761,[(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(5305678314021330,7074237752028440),(4079545190056917,4419507289228326),(-6592706904516986,-6458161865649292),(-339962099171410,0),(-6996342021120067,-6727251943384680),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f34761 : AnnotatedLeaf := [⟨⟨12118116337927875,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4602372795173140,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10282546477785636,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨45054558427041282,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t34761 : CornerProof.Search := .done
def c34769 : Cut := ⟨34769,[(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(4759469388399736,5439393586742556),(-6727251943384680,-6458161865649292),(-1019886297514230,-679924198342820),(-7534522176590841,-7265432098855454),(0,1359848396685639),(-2152720621883098,-1137642412367044)]⟩
def f34769 : AnnotatedLeaf := [⟨⟨12118116337927875,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4602372795173140,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10282546477785636,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨45054558427041282,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t34769 : CornerProof.Search := .done
def c34776 : Cut := ⟨34776,[(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8072702332061615,-7534522176590841),(10878787173485113,11218749272656522),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-2421810699618486,-2152720621883098)]⟩
def f34776 : AnnotatedLeaf := [⟨⟨10532206708877101,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1964551940863691,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25943723281114185,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨33617112107072957,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t34776 : CornerProof.Search := .done
def c34777 : Cut := ⟨34777,[(66026219018932111,68384298269608258),(339342342167614244,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6592706904516986,-6458161865649292),(-2039772595028460,-1359848396685640),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f34777 : AnnotatedLeaf := [⟨⟨12118116337927875,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4602372795173140,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10282546477785636,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨45054558427041282,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t34777 : CornerProof.Search := .done
def c34816 : Cut := ⟨34816,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4840571921857283),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f34816 : AnnotatedLeaf := [⟨⟨3680243328928901,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨24249861120552694,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13334945422338468,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 4 7 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨30792544166107871,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t34816 : CornerProof.Search := .done
def c34821 : Cut := ⟨34821,[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4770451235947094),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f34821 : AnnotatedLeaf := [⟨⟨10138166817918948,[5, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨2951485101679942,[4, 0, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12713635290216262,[2, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨46254306828112782,[4, 0, 6, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t34821 : CornerProof.Search := .done
def c34856 : Cut := ⟨34856,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(-4223719285215900,0),(-6799241983428197,-5439393586742557),(4305441243766194,4843621399236968)]⟩
def f34856 : AnnotatedLeaf := [⟨⟨7882444343067630,[4, 0, 6, 2, 7, 1, 9, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32986084406207138,[4, 11, 6, 2, 1, 9, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23219799326989989,[4, 0, 6, 2, 7, 1, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7969265961663177,[2, 7, 1, 8, 4, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t34856 : CornerProof.Search := .done
def c34863 : Cut := ⟨34863,[(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2421810699618486,-2152720621883098)]⟩
def f34863 : AnnotatedLeaf := [⟨⟨7347869221678704,[2, 7, 1, 8, 4, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨22948672950756011,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19722475694013366,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22038576171479853,[2, 7, 1, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t34863 : CornerProof.Search := .done
def c34864 : Cut := ⟨34864,[(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2421810699618486,-2152720621883098)]⟩
def f34864 : AnnotatedLeaf := [⟨⟨7347869221678704,[2, 7, 1, 8, 4, 0, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22948672950756011,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19722475694013366,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22038576171479853,[2, 7, 1, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t34864 : CornerProof.Search := .done
def c34884 : Cut := ⟨34884,[(63668139768255964,66026219018932111),(346637649849393573,350174768725407793),(7074237752028440,7958517471031995),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-2039772595028460,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f34884 : AnnotatedLeaf := [⟨⟨1454448884759159,[2, 1, 8, 5, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1980438984988943,[0, 9, 2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨29458078957642018,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨39164627210537814,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34884 : CornerProof.Search := .done
def c34935 : Cut := ⟨34935,[(71921417145622478,73100456770960552),(345311230270888240,345753370130390018),(5305678314021330,7074237752028440),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-13258521867684984,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-2379734694199870),(-2152720621883098,-1614540466412324)]⟩
def f34935 : AnnotatedLeaf := [⟨⟨682562244874946,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨26147843808050502,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18724553264438716,[6, 2, 10, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26502634720563770,[0, 9, 6, 2, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t34935 : CornerProof.Search := .done
def c34938 : Cut := ⟨34938,[(72510936958291515,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-12918559768513574,-12748578718927869),(-9687242798473938,-9149062643003164),(-13768465016442098,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f34938 : AnnotatedLeaf := [⟨⟨4842007092957736,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨18751266023354892,[2, 10, 1, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨25839765527909013,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨22624555393706293,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t34938 : CornerProof.Search := .done
def cuts : List Cut := [c34676,c34704,c34707,c34720,c34723,c34729,c34761,c34769,c34776,c34777,c34816,c34821,c34856,c34863,c34864,c34884,c34935,c34938]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34676,t34676,c34676.box),(f34704,t34704,c34704.box),(f34707,t34707,c34707.box),(f34720,t34720,c34720.box),(f34723,t34723,c34723.box),(f34729,t34729,c34729.box),(f34761,t34761,c34761.box),(f34769,t34769,c34769.box),(f34776,t34776,c34776.box),(f34777,t34777,c34777.box),(f34816,t34816,c34816.box),(f34821,t34821,c34821.box),(f34856,t34856,c34856.box),(f34863,t34863,c34863.box),(f34864,t34864,c34864.box),(f34884,t34884,c34884.box),(f34935,t34935,c34935.box),(f34938,t34938,c34938.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34676 : FifthStrict.CornerKernel.rawCheck f34676 t34676 c34676.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34676 : StrictCut c34676 := physical c34676 f34676 t34676 check34676
theorem check34704 : FifthStrict.CornerKernel.rawCheck f34704 t34704 c34704.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34704 : StrictCut c34704 := physical c34704 f34704 t34704 check34704
theorem check34707 : FifthStrict.CornerKernel.rawCheck f34707 t34707 c34707.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34707 : StrictCut c34707 := physical c34707 f34707 t34707 check34707
theorem check34720 : FifthStrict.CornerKernel.rawCheck f34720 t34720 c34720.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34720 : StrictCut c34720 := physical c34720 f34720 t34720 check34720
theorem check34723 : FifthStrict.CornerKernel.rawCheck f34723 t34723 c34723.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34723 : StrictCut c34723 := physical c34723 f34723 t34723 check34723
theorem check34729 : FifthStrict.CornerKernel.rawCheck f34729 t34729 c34729.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34729 : StrictCut c34729 := physical c34729 f34729 t34729 check34729
theorem check34761 : FifthStrict.CornerKernel.rawCheck f34761 t34761 c34761.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34761 : StrictCut c34761 := physical c34761 f34761 t34761 check34761
theorem check34769 : FifthStrict.CornerKernel.rawCheck f34769 t34769 c34769.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34769 : StrictCut c34769 := physical c34769 f34769 t34769 check34769
theorem check34776 : FifthStrict.CornerKernel.rawCheck f34776 t34776 c34776.box = true := check_of_batch batchCheckOK 8 rfl
theorem area34776 : StrictCut c34776 := physical c34776 f34776 t34776 check34776
theorem check34777 : FifthStrict.CornerKernel.rawCheck f34777 t34777 c34777.box = true := check_of_batch batchCheckOK 9 rfl
theorem area34777 : StrictCut c34777 := physical c34777 f34777 t34777 check34777
theorem check34816 : FifthStrict.CornerKernel.rawCheck f34816 t34816 c34816.box = true := check_of_batch batchCheckOK 10 rfl
theorem area34816 : StrictCut c34816 := physical c34816 f34816 t34816 check34816
theorem check34821 : FifthStrict.CornerKernel.rawCheck f34821 t34821 c34821.box = true := check_of_batch batchCheckOK 11 rfl
theorem area34821 : StrictCut c34821 := physical c34821 f34821 t34821 check34821
theorem check34856 : FifthStrict.CornerKernel.rawCheck f34856 t34856 c34856.box = true := check_of_batch batchCheckOK 12 rfl
theorem area34856 : StrictCut c34856 := physical c34856 f34856 t34856 check34856
theorem check34863 : FifthStrict.CornerKernel.rawCheck f34863 t34863 c34863.box = true := check_of_batch batchCheckOK 13 rfl
theorem area34863 : StrictCut c34863 := physical c34863 f34863 t34863 check34863
theorem check34864 : FifthStrict.CornerKernel.rawCheck f34864 t34864 c34864.box = true := check_of_batch batchCheckOK 14 rfl
theorem area34864 : StrictCut c34864 := physical c34864 f34864 t34864 check34864
theorem check34884 : FifthStrict.CornerKernel.rawCheck f34884 t34884 c34884.box = true := check_of_batch batchCheckOK 15 rfl
theorem area34884 : StrictCut c34884 := physical c34884 f34884 t34884 check34884
theorem check34935 : FifthStrict.CornerKernel.rawCheck f34935 t34935 c34935.box = true := check_of_batch batchCheckOK 16 rfl
theorem area34935 : StrictCut c34935 := physical c34935 f34935 t34935 check34935
theorem check34938 : FifthStrict.CornerKernel.rawCheck f34938 t34938 c34938.box = true := check_of_batch batchCheckOK 17 rfl
theorem area34938 : StrictCut c34938 := physical c34938 f34938 t34938 check34938
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34676
  · exact area34704
  · exact area34707
  · exact area34720
  · exact area34723
  · exact area34729
  · exact area34761
  · exact area34769
  · exact area34776
  · exact area34777
  · exact area34816
  · exact area34821
  · exact area34856
  · exact area34863
  · exact area34864
  · exact area34884
  · exact area34935
  · exact area34938
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0592
