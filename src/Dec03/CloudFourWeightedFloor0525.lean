import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0525
def c26523 : Cut := ⟨26523,[(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f26523 : AnnotatedLeaf := [⟨⟨27514975417539703,[0, 9, 2, 3, 10, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨21633349094094820,[4, 0, 8, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8546562086200845,[0, 9, 8, 10, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14362707440092566,[0, 8, 5, 10, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t26523 : CornerProof.Search := .done
def c26540 : Cut := ⟨26540,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(8610882487532388,12370149506345241),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]⟩
def f26540 : AnnotatedLeaf := [⟨⟨10479636020815027,[4, 0, 8, 1, 11, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21702547637340756,[0, 8, 3, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17094621656227862,[4, 0, 8, 10, 11, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨22780788723544289,[0, 2, 3, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t26540 : CornerProof.Search := .done
def c26550 : Cut := ⟨26550,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26550 : AnnotatedLeaf := [⟨⟨5067853390898330,[9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23997827363556460,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨21766455733665777,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21225457549807367,[9, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t26550 : CornerProof.Search := .done
def c26561 : Cut := ⟨26561,[(58362461454234633,58951981266903670),(321877817717294032,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2547083907717332),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26561 : AnnotatedLeaf := [⟨⟨5067853390898330,[9, 6, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨23997827363556460,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨21766455733665777,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21225457549807367,[9, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t26561 : CornerProof.Search := .done
def c26565 : Cut := ⟨26565,[(58951981266903670,61310060517579817),(328952055469322472,339563412097365133),(5305678314021330,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f26565 : AnnotatedLeaf := [⟨⟨29424068968811145,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11359008224178036,[0, 9, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨16690427031745446,[0, 9, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨14584089813193307,[0, 9, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t26565 : CornerProof.Search := .done
def c26570 : Cut := ⟨26570,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-3059658892542689,-2719696793371279),(-538180155470775,0)]⟩
def f26570 : AnnotatedLeaf := [⟨⟨13693197044920596,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16599431926051244,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨30386934851572136,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11378030215383958,[2, 7, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t26570 : CornerProof.Search := .done
def c26587 : Cut := ⟨26587,[(58951981266903670,60131020892241743),(330720614907329582,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f26587 : AnnotatedLeaf := [⟨⟨19278315514332222,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9668784741357963,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16521393407592980,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨26589100374644770,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26587 : CornerProof.Search := .done
def c26588 : Cut := ⟨26588,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-6799241983428197),(-3229080932824647,-1076360310941549),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f26588 : AnnotatedLeaf := [⟨⟨10259827788966842,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16275403625411865,[2, 7, 10, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13577282172732235,[4, 12, 0, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨31945080450816991,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t26588 : CornerProof.Search := .done
def c26595 : Cut := ⟨26595,[(59541501079572706,60131020892241743),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3767261088295421,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f26595 : AnnotatedLeaf := [⟨⟨19278315514332222,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9668784741357963,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16521393407592980,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨26589100374644770,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26595 : CornerProof.Search := .done
def c26596 : Cut := ⟨26596,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,2652839157010665),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2464425921020484),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f26596 : AnnotatedLeaf := [⟨⟨19278315514332222,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨9668784741357963,[0, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨16521393407592980,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨26589100374644770,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 8 .terminal)⟩]
def t26596 : CornerProof.Search := .done
def c26600 : Cut := ⟨26600,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f26600 : AnnotatedLeaf := [⟨⟨19278315514332222,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9668784741357963,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16521393407592980,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨26589100374644770,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26600 : CornerProof.Search := .done
def c26601 : Cut := ⟨26601,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-9518938776799475,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f26601 : AnnotatedLeaf := [⟨⟨19278315514332222,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9668784741357963,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16521393407592980,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨26589100374644770,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26601 : CornerProof.Search := .done
def c26609 : Cut := ⟨26609,[(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-7479166181771017),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2319174384686650),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]⟩
def f26609 : AnnotatedLeaf := [⟨⟨25135834052197201,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨2904617767509866,[2, 7, 1, 5, 12, 0, 9]⟩,(.rotate 6 .terminal)⟩,⟨⟨7777019118793172,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36240123099427695,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26609 : CornerProof.Search := .done
def c26623 : Cut := ⟨26623,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f26623 : AnnotatedLeaf := [⟨⟨4750022840729771,[4, 0, 9, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25233927352095818,[0, 9, 2, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24251361960372678,[0, 2, 10, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17822281884729668,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t26623 : CornerProof.Search := .done
def c26640 : Cut := ⟨26640,[(60131020892241743,61310060517579817),(334257733783343802,339563412097365133),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f26640 : AnnotatedLeaf := [⟨⟨20055122338850061,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3372018703185940,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10732420772788745,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37898032223103189,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t26640 : CornerProof.Search := .done
def c26646 : Cut := ⟨26646,[(61310060517579817,66026219018932111),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-6799241983428197),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f26646 : AnnotatedLeaf := [⟨⟨3721353987767390,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24845414541202783,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33379790815014124,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10111034693943638,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t26646 : CornerProof.Search := .done
def c26656 : Cut := ⟨26656,[(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f26656 : AnnotatedLeaf := [⟨⟨1880104117553087,[5, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4757192998932086,[5, 12, 9, 6, 2, 1]⟩,(.rotate 5 .terminal)⟩,⟨⟨1717368886889861,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨63702928034552900,[4, 0, 6, 2, 1]⟩,.terminal⟩]
def t26656 : CornerProof.Search := .done
def c26680 : Cut := ⟨26680,[(66026219018932111,66615738831601147),(338679132378361577,339563412097365133),(0,1768559438007110),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f26680 : AnnotatedLeaf := [⟨⟨3462058410559202,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34581293909809312,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18658259629405476,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15355982088153944,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t26680 : CornerProof.Search := .done
def cuts : List Cut := [c26523,c26540,c26550,c26561,c26565,c26570,c26587,c26588,c26595,c26596,c26600,c26601,c26609,c26623,c26640,c26646,c26656,c26680]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26523,t26523,c26523.box),(f26540,t26540,c26540.box),(f26550,t26550,c26550.box),(f26561,t26561,c26561.box),(f26565,t26565,c26565.box),(f26570,t26570,c26570.box),(f26587,t26587,c26587.box),(f26588,t26588,c26588.box),(f26595,t26595,c26595.box),(f26596,t26596,c26596.box),(f26600,t26600,c26600.box),(f26601,t26601,c26601.box),(f26609,t26609,c26609.box),(f26623,t26623,c26623.box),(f26640,t26640,c26640.box),(f26646,t26646,c26646.box),(f26656,t26656,c26656.box),(f26680,t26680,c26680.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26523 : FifthStrict.CornerKernel.rawCheck f26523 t26523 c26523.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26523 : StrictCut c26523 := physical c26523 f26523 t26523 check26523
theorem check26540 : FifthStrict.CornerKernel.rawCheck f26540 t26540 c26540.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26540 : StrictCut c26540 := physical c26540 f26540 t26540 check26540
theorem check26550 : FifthStrict.CornerKernel.rawCheck f26550 t26550 c26550.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26550 : StrictCut c26550 := physical c26550 f26550 t26550 check26550
theorem check26561 : FifthStrict.CornerKernel.rawCheck f26561 t26561 c26561.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26561 : StrictCut c26561 := physical c26561 f26561 t26561 check26561
theorem check26565 : FifthStrict.CornerKernel.rawCheck f26565 t26565 c26565.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26565 : StrictCut c26565 := physical c26565 f26565 t26565 check26565
theorem check26570 : FifthStrict.CornerKernel.rawCheck f26570 t26570 c26570.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26570 : StrictCut c26570 := physical c26570 f26570 t26570 check26570
theorem check26587 : FifthStrict.CornerKernel.rawCheck f26587 t26587 c26587.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26587 : StrictCut c26587 := physical c26587 f26587 t26587 check26587
theorem check26588 : FifthStrict.CornerKernel.rawCheck f26588 t26588 c26588.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26588 : StrictCut c26588 := physical c26588 f26588 t26588 check26588
theorem check26595 : FifthStrict.CornerKernel.rawCheck f26595 t26595 c26595.box = true := check_of_batch batchCheckOK 8 rfl
theorem area26595 : StrictCut c26595 := physical c26595 f26595 t26595 check26595
theorem check26596 : FifthStrict.CornerKernel.rawCheck f26596 t26596 c26596.box = true := check_of_batch batchCheckOK 9 rfl
theorem area26596 : StrictCut c26596 := physical c26596 f26596 t26596 check26596
theorem check26600 : FifthStrict.CornerKernel.rawCheck f26600 t26600 c26600.box = true := check_of_batch batchCheckOK 10 rfl
theorem area26600 : StrictCut c26600 := physical c26600 f26600 t26600 check26600
theorem check26601 : FifthStrict.CornerKernel.rawCheck f26601 t26601 c26601.box = true := check_of_batch batchCheckOK 11 rfl
theorem area26601 : StrictCut c26601 := physical c26601 f26601 t26601 check26601
theorem check26609 : FifthStrict.CornerKernel.rawCheck f26609 t26609 c26609.box = true := check_of_batch batchCheckOK 12 rfl
theorem area26609 : StrictCut c26609 := physical c26609 f26609 t26609 check26609
theorem check26623 : FifthStrict.CornerKernel.rawCheck f26623 t26623 c26623.box = true := check_of_batch batchCheckOK 13 rfl
theorem area26623 : StrictCut c26623 := physical c26623 f26623 t26623 check26623
theorem check26640 : FifthStrict.CornerKernel.rawCheck f26640 t26640 c26640.box = true := check_of_batch batchCheckOK 14 rfl
theorem area26640 : StrictCut c26640 := physical c26640 f26640 t26640 check26640
theorem check26646 : FifthStrict.CornerKernel.rawCheck f26646 t26646 c26646.box = true := check_of_batch batchCheckOK 15 rfl
theorem area26646 : StrictCut c26646 := physical c26646 f26646 t26646 check26646
theorem check26656 : FifthStrict.CornerKernel.rawCheck f26656 t26656 c26656.box = true := check_of_batch batchCheckOK 16 rfl
theorem area26656 : StrictCut c26656 := physical c26656 f26656 t26656 check26656
theorem check26680 : FifthStrict.CornerKernel.rawCheck f26680 t26680 c26680.box = true := check_of_batch batchCheckOK 17 rfl
theorem area26680 : StrictCut c26680 := physical c26680 f26680 t26680 check26680
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26523
  · exact area26540
  · exact area26550
  · exact area26561
  · exact area26565
  · exact area26570
  · exact area26587
  · exact area26588
  · exact area26595
  · exact area26596
  · exact area26600
  · exact area26601
  · exact area26609
  · exact area26623
  · exact area26640
  · exact area26646
  · exact area26656
  · exact area26680
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0525
