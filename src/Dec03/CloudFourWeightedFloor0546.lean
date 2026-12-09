import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0546
def c29597 : Cut := ⟨29597,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]⟩
def f29597 : AnnotatedLeaf := [⟨⟨20894600906547166,[2, 7, 1, 11, 3, 4, 12, 0, 9]⟩,(.rotate 8 .terminal)⟩,⟨⟨20839505814316049,[0, 9, 6, 2, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨7805324911415995,[0, 9, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22518162405648724,[0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩]
def t29597 : CornerProof.Search := .done
def c29604 : Cut := ⟨29604,[(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f29604 : AnnotatedLeaf := [⟨⟨1865857034175096,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10911009023695865,[2, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨34246406673863606,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25034321306193367,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t29604 : CornerProof.Search := .done
def c29606 : Cut := ⟨29606,[(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-5919981710178518,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f29606 : AnnotatedLeaf := [⟨⟨14973791996083694,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33892082478386921,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3959322246522608,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19232397316934710,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t29606 : CornerProof.Search := .done
def c29621 : Cut := ⟨29621,[(9432317002704587,14148475504056880),(307729342213237151,311266461089251372),(7074237752028440,10611356628042660),(-19037877553598949,-10878787173485114),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f29621 : AnnotatedLeaf := [⟨⟨23099833281707389,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28075825340907167,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12200747783111253,[4, 12, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8681187632202126,[4, 12, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t29621 : CornerProof.Search := .done
def c29625 : Cut := ⟨29625,[(16506554754733027,18864634005409174),(318340698841279812,332489174345336692),(17685594380071100,21222713256085320),(-21757574346970227,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(8610882487532388,12390998650604175),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f29625 : AnnotatedLeaf := [⟨⟨5101464367406945,[9, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨8603202012699073,[5, 0, 9, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4950663675756250,[9, 7, 1, 11, 5, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨53402263982065665,[9, 7, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t29625 : CornerProof.Search := .done
def c29639 : Cut := ⟨29639,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-6799241983428197),(-3229080932824647,-1076360310941549),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f29639 : AnnotatedLeaf := [⟨⟨15180806113880070,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨33816275151270448,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨3621493619588274,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19439019153189143,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29639 : CornerProof.Search := .done
def c29645 : Cut := ⟨29645,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-6458161865649292,-2152720621883098),(0,1359848396685639),(0,2152720621883097)]⟩
def f29645 : AnnotatedLeaf := [⟨⟨28013539793502924,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6964847232033156,[0, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34551421137164196,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2527785875227658,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t29645 : CornerProof.Search := .done
def c29646 : Cut := ⟨29646,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-6458161865649292,-2152720621883098),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f29646 : AnnotatedLeaf := [⟨⟨1130583362224713,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42090621148644790,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15686262826227994,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13150126700830438,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t29646 : CornerProof.Search := .done
def c29648 : Cut := ⟨29648,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-10878787173485114,0),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f29648 : AnnotatedLeaf := [⟨⟨25300455365248536,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11289483177699173,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21811027751091472,[0, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13656627743888753,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t29648 : CornerProof.Search := .done
def c29650 : Cut := ⟨29650,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-6799241983428197),(-4305441243766195,0),(-2719696793371279,0),(1076360310941548,2152720621883097)]⟩
def f29650 : AnnotatedLeaf := [⟨⟨11440200005750608,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14747470204827515,[5, 0, 2, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨17091833260603209,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨28778090566746602,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29650 : CornerProof.Search := .done
def c29652 : Cut := ⟨29652,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-2719696793371279),(-4305441243766195,0),(0,1359848396685639),(0,2152720621883097)]⟩
def f29652 : AnnotatedLeaf := [⟨⟨17509450235517591,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8320481520475472,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨20907618203862313,[0, 2, 7, 10, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨25320044078072559,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29652 : CornerProof.Search := .done
def c29654 : Cut := ⟨29654,[(66026219018932111,75458536021636699),(332489174345336692,336026293221350912),(0,14148475504056880),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f29654 : AnnotatedLeaf := [⟨⟨2086209805261426,[0, 9, 2, 7, 1, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11776008486595888,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31986141822261158,[0, 6, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨26209233923809461,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩]
def t29654 : CornerProof.Search := .done
def c29665 : Cut := ⟨29665,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]⟩
def f29665 : AnnotatedLeaf := [⟨⟨24373075643189878,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨13351517588103281,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12836623060318645,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21496377746316130,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t29665 : CornerProof.Search := .done
def c29667 : Cut := ⟨29667,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-4079545190056918,0),(-8610882487532389,-4414888082198522),(-679924198342820,0),(-1614540466412324,-1076360310941549)]⟩
def f29667 : AnnotatedLeaf := [⟨⟨24373075643189878,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨13351517588103281,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12836623060318645,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21496377746316130,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29667 : CornerProof.Search := .done
def c29686 : Cut := ⟨29686,[(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,339962099171409),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4036351166030808,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f29686 : AnnotatedLeaf := [⟨⟨10432916316366116,[0, 9, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16243752815390111,[0, 9, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨25262119907324704,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20118804998847003,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29686 : CornerProof.Search := .done
def c29687 : Cut := ⟨29687,[(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2379734694199868,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29687 : AnnotatedLeaf := [⟨⟨14711446998841969,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨20366206244932731,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3777053711548120,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨33202887082605114,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29687 : CornerProof.Search := .done
def c29691 : Cut := ⟨29691,[(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29691 : AnnotatedLeaf := [⟨⟨8517052259110336,[0, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2567399897837979,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47979129110553857,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12994012770425762,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t29691 : CornerProof.Search := .done
def c29693 : Cut := ⟨29693,[(63668139768255964,66026219018932111),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f29693 : AnnotatedLeaf := [⟨⟨146203345239684,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29488924465237976,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20335770743180156,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨22086695484270118,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t29693 : CornerProof.Search := .done
def cuts : List Cut := [c29597,c29604,c29606,c29621,c29625,c29639,c29645,c29646,c29648,c29650,c29652,c29654,c29665,c29667,c29686,c29687,c29691,c29693]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29597,t29597,c29597.box),(f29604,t29604,c29604.box),(f29606,t29606,c29606.box),(f29621,t29621,c29621.box),(f29625,t29625,c29625.box),(f29639,t29639,c29639.box),(f29645,t29645,c29645.box),(f29646,t29646,c29646.box),(f29648,t29648,c29648.box),(f29650,t29650,c29650.box),(f29652,t29652,c29652.box),(f29654,t29654,c29654.box),(f29665,t29665,c29665.box),(f29667,t29667,c29667.box),(f29686,t29686,c29686.box),(f29687,t29687,c29687.box),(f29691,t29691,c29691.box),(f29693,t29693,c29693.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29597 : FifthStrict.CornerKernel.rawCheck f29597 t29597 c29597.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29597 : StrictCut c29597 := physical c29597 f29597 t29597 check29597
theorem check29604 : FifthStrict.CornerKernel.rawCheck f29604 t29604 c29604.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29604 : StrictCut c29604 := physical c29604 f29604 t29604 check29604
theorem check29606 : FifthStrict.CornerKernel.rawCheck f29606 t29606 c29606.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29606 : StrictCut c29606 := physical c29606 f29606 t29606 check29606
theorem check29621 : FifthStrict.CornerKernel.rawCheck f29621 t29621 c29621.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29621 : StrictCut c29621 := physical c29621 f29621 t29621 check29621
theorem check29625 : FifthStrict.CornerKernel.rawCheck f29625 t29625 c29625.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29625 : StrictCut c29625 := physical c29625 f29625 t29625 check29625
theorem check29639 : FifthStrict.CornerKernel.rawCheck f29639 t29639 c29639.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29639 : StrictCut c29639 := physical c29639 f29639 t29639 check29639
theorem check29645 : FifthStrict.CornerKernel.rawCheck f29645 t29645 c29645.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29645 : StrictCut c29645 := physical c29645 f29645 t29645 check29645
theorem check29646 : FifthStrict.CornerKernel.rawCheck f29646 t29646 c29646.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29646 : StrictCut c29646 := physical c29646 f29646 t29646 check29646
theorem check29648 : FifthStrict.CornerKernel.rawCheck f29648 t29648 c29648.box = true := check_of_batch batchCheckOK 8 rfl
theorem area29648 : StrictCut c29648 := physical c29648 f29648 t29648 check29648
theorem check29650 : FifthStrict.CornerKernel.rawCheck f29650 t29650 c29650.box = true := check_of_batch batchCheckOK 9 rfl
theorem area29650 : StrictCut c29650 := physical c29650 f29650 t29650 check29650
theorem check29652 : FifthStrict.CornerKernel.rawCheck f29652 t29652 c29652.box = true := check_of_batch batchCheckOK 10 rfl
theorem area29652 : StrictCut c29652 := physical c29652 f29652 t29652 check29652
theorem check29654 : FifthStrict.CornerKernel.rawCheck f29654 t29654 c29654.box = true := check_of_batch batchCheckOK 11 rfl
theorem area29654 : StrictCut c29654 := physical c29654 f29654 t29654 check29654
theorem check29665 : FifthStrict.CornerKernel.rawCheck f29665 t29665 c29665.box = true := check_of_batch batchCheckOK 12 rfl
theorem area29665 : StrictCut c29665 := physical c29665 f29665 t29665 check29665
theorem check29667 : FifthStrict.CornerKernel.rawCheck f29667 t29667 c29667.box = true := check_of_batch batchCheckOK 13 rfl
theorem area29667 : StrictCut c29667 := physical c29667 f29667 t29667 check29667
theorem check29686 : FifthStrict.CornerKernel.rawCheck f29686 t29686 c29686.box = true := check_of_batch batchCheckOK 14 rfl
theorem area29686 : StrictCut c29686 := physical c29686 f29686 t29686 check29686
theorem check29687 : FifthStrict.CornerKernel.rawCheck f29687 t29687 c29687.box = true := check_of_batch batchCheckOK 15 rfl
theorem area29687 : StrictCut c29687 := physical c29687 f29687 t29687 check29687
theorem check29691 : FifthStrict.CornerKernel.rawCheck f29691 t29691 c29691.box = true := check_of_batch batchCheckOK 16 rfl
theorem area29691 : StrictCut c29691 := physical c29691 f29691 t29691 check29691
theorem check29693 : FifthStrict.CornerKernel.rawCheck f29693 t29693 c29693.box = true := check_of_batch batchCheckOK 17 rfl
theorem area29693 : StrictCut c29693 := physical c29693 f29693 t29693 check29693
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29597
  · exact area29604
  · exact area29606
  · exact area29621
  · exact area29625
  · exact area29639
  · exact area29645
  · exact area29646
  · exact area29648
  · exact area29650
  · exact area29652
  · exact area29654
  · exact area29665
  · exact area29667
  · exact area29686
  · exact area29687
  · exact area29691
  · exact area29693
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0546
