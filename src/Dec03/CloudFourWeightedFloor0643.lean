import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0643
def c17425 : Cut := ⟨17425,[(0,4716158501352293),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f17425 : AnnotatedLeaf := [⟨⟨10886302935544760,[2, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9799994928544779,[4, 12, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23553274689991390,[5, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16494620713253184,[5, 12, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11323400770593820,[2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t17425 : CornerProof.Search := .done
def c17429 : Cut := ⟨17429,[(0,4716158501352293),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]⟩
def f17429 : AnnotatedLeaf := [⟨⟨7266419792296930,[4, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨12051681385834610,[2, 7, 10, 1, 8, 5, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13261802496819141,[5, 0, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨34417525805593145,[5, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5060164557384107,[2, 7, 10, 1, 11, 4, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t17429 : CornerProof.Search := .done
def c17440 : Cut := ⟨17440,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f17440 : AnnotatedLeaf := [⟨⟨3136781207699959,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20040652289220994,[0, 9, 2, 1, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3483666681571326,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22226852742791557,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23169641116644098,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17440 : CornerProof.Search := .done
def c17441 : Cut := ⟨17441,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f17441 : AnnotatedLeaf := [⟨⟨3136781207699959,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20040652289220994,[0, 9, 2, 1, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3483666681571326,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22226852742791557,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23169641116644098,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17441 : CornerProof.Search := .done
def c17443 : Cut := ⟨17443,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f17443 : AnnotatedLeaf := [⟨⟨3136781207699959,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20040652289220994,[0, 9, 2, 1, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3483666681571326,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22226852742791557,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23169641116644098,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17443 : CornerProof.Search := .done
def c17444 : Cut := ⟨17444,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f17444 : AnnotatedLeaf := [⟨⟨3136781207699959,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20040652289220994,[0, 9, 2, 1, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3483666681571326,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22226852742791557,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23169641116644098,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17444 : CornerProof.Search := .done
def c17445 : Cut := ⟨17445,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f17445 : AnnotatedLeaf := [⟨⟨3136781207699959,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20040652289220994,[0, 9, 2, 1, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3483666681571326,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22226852742791557,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23169641116644098,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17445 : CornerProof.Search := .done
def c17447 : Cut := ⟨17447,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f17447 : AnnotatedLeaf := [⟨⟨4426443665897564,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19174705177727073,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7277963555699031,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10121018335534168,[0, 9, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31057463303070098,[0, 9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t17447 : CornerProof.Search := .done
def c17451 : Cut := ⟨17451,[(60720540704910780,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4349157865493064),(-1359848396685640,0),(-1345450388676937,-1076360310941549)]⟩
def f17451 : AnnotatedLeaf := [⟨⟨3136781207699959,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20040652289220994,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3483666681571326,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22226852742791557,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23169641116644098,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17451 : CornerProof.Search := .done
def c17469 : Cut := ⟨17469,[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17469 : AnnotatedLeaf := [⟨⟨5864746315891967,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7281263721445074,[0, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22727819956072722,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7580682047578072,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28603081996940099,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17469 : CornerProof.Search := .done
def c17473 : Cut := ⟨17473,[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17473 : AnnotatedLeaf := [⟨⟨4548774550685506,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1014049299130784,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25380303610181063,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15483921859577760,[0, 9, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25630544718352821,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t17473 : CornerProof.Search := .done
def c17513 : Cut := ⟨17513,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-11839963420357035),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f17513 : AnnotatedLeaf := [⟨⟨5271668722708504,[7, 10, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2076891531296332,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6514418736009757,[2, 8, 1, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8062766158241769,[0, 9, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨50131848889671570,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t17513 : CornerProof.Search := .done
def c17528 : Cut := ⟨17528,[(66026219018932111,67205258644270184),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17528 : AnnotatedLeaf := [⟨⟨10278393644243496,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3785736655406744,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5994234250588434,[0, 9, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨36843097118986875,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15156132368702384,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17528 : CornerProof.Search := .done
def c17536 : Cut := ⟨17536,[(66026219018932111,70742377520284405),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17536 : AnnotatedLeaf := [⟨⟨11282457129934911,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨4914351332104747,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5940223480977305,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨36453733981660526,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13466828113250445,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t17536 : CornerProof.Search := .done
def c17572 : Cut := ⟨17572,[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f17572 : AnnotatedLeaf := [⟨⟨11732442093220145,[5, 9, 6, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10311156996962286,[0, 9, 6, 2, 10, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1613142115129280,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16596135562758249,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31804717269857973,[2, 7, 10, 1, 11, 4, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t17572 : CornerProof.Search := .done
def c17573 : Cut := ⟨17573,[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f17573 : AnnotatedLeaf := [⟨⟨1984895100646738,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4052864248621373,[0, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4214550897337846,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19484584648148423,[0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42320699143173554,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t17573 : CornerProof.Search := .done
def c17577 : Cut := ⟨17577,[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f17577 : AnnotatedLeaf := [⟨⟨2869648574506612,[4, 9, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8262272531320505,[0, 9, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10241292918455624,[0, 6, 2, 1, 11, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11112942576709408,[2, 7, 10, 1, 11, 4, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39571437436935785,[2, 7, 10, 1, 8, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t17577 : CornerProof.Search := .done
def c17584 : Cut := ⟨17584,[(64847179393594037,66026219018932111),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f17584 : AnnotatedLeaf := [⟨⟨8025297514441506,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6751905656551221,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30818413346770646,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18414150334255969,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8047827185908592,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t17584 : CornerProof.Search := .done
def cuts : List Cut := [c17425,c17429,c17440,c17441,c17443,c17444,c17445,c17447,c17451,c17469,c17473,c17513,c17528,c17536,c17572,c17573,c17577,c17584]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17425,t17425,c17425.box),(f17429,t17429,c17429.box),(f17440,t17440,c17440.box),(f17441,t17441,c17441.box),(f17443,t17443,c17443.box),(f17444,t17444,c17444.box),(f17445,t17445,c17445.box),(f17447,t17447,c17447.box),(f17451,t17451,c17451.box),(f17469,t17469,c17469.box),(f17473,t17473,c17473.box),(f17513,t17513,c17513.box),(f17528,t17528,c17528.box),(f17536,t17536,c17536.box),(f17572,t17572,c17572.box),(f17573,t17573,c17573.box),(f17577,t17577,c17577.box),(f17584,t17584,c17584.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17425 : FifthStrict.CornerKernel.rawCheck f17425 t17425 c17425.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17425 : StrictCut c17425 := physical c17425 f17425 t17425 check17425
theorem check17429 : FifthStrict.CornerKernel.rawCheck f17429 t17429 c17429.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17429 : StrictCut c17429 := physical c17429 f17429 t17429 check17429
theorem check17440 : FifthStrict.CornerKernel.rawCheck f17440 t17440 c17440.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17440 : StrictCut c17440 := physical c17440 f17440 t17440 check17440
theorem check17441 : FifthStrict.CornerKernel.rawCheck f17441 t17441 c17441.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17441 : StrictCut c17441 := physical c17441 f17441 t17441 check17441
theorem check17443 : FifthStrict.CornerKernel.rawCheck f17443 t17443 c17443.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17443 : StrictCut c17443 := physical c17443 f17443 t17443 check17443
theorem check17444 : FifthStrict.CornerKernel.rawCheck f17444 t17444 c17444.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17444 : StrictCut c17444 := physical c17444 f17444 t17444 check17444
theorem check17445 : FifthStrict.CornerKernel.rawCheck f17445 t17445 c17445.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17445 : StrictCut c17445 := physical c17445 f17445 t17445 check17445
theorem check17447 : FifthStrict.CornerKernel.rawCheck f17447 t17447 c17447.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17447 : StrictCut c17447 := physical c17447 f17447 t17447 check17447
theorem check17451 : FifthStrict.CornerKernel.rawCheck f17451 t17451 c17451.box = true := check_of_batch batchCheckOK 8 rfl
theorem area17451 : StrictCut c17451 := physical c17451 f17451 t17451 check17451
theorem check17469 : FifthStrict.CornerKernel.rawCheck f17469 t17469 c17469.box = true := check_of_batch batchCheckOK 9 rfl
theorem area17469 : StrictCut c17469 := physical c17469 f17469 t17469 check17469
theorem check17473 : FifthStrict.CornerKernel.rawCheck f17473 t17473 c17473.box = true := check_of_batch batchCheckOK 10 rfl
theorem area17473 : StrictCut c17473 := physical c17473 f17473 t17473 check17473
theorem check17513 : FifthStrict.CornerKernel.rawCheck f17513 t17513 c17513.box = true := check_of_batch batchCheckOK 11 rfl
theorem area17513 : StrictCut c17513 := physical c17513 f17513 t17513 check17513
theorem check17528 : FifthStrict.CornerKernel.rawCheck f17528 t17528 c17528.box = true := check_of_batch batchCheckOK 12 rfl
theorem area17528 : StrictCut c17528 := physical c17528 f17528 t17528 check17528
theorem check17536 : FifthStrict.CornerKernel.rawCheck f17536 t17536 c17536.box = true := check_of_batch batchCheckOK 13 rfl
theorem area17536 : StrictCut c17536 := physical c17536 f17536 t17536 check17536
theorem check17572 : FifthStrict.CornerKernel.rawCheck f17572 t17572 c17572.box = true := check_of_batch batchCheckOK 14 rfl
theorem area17572 : StrictCut c17572 := physical c17572 f17572 t17572 check17572
theorem check17573 : FifthStrict.CornerKernel.rawCheck f17573 t17573 c17573.box = true := check_of_batch batchCheckOK 15 rfl
theorem area17573 : StrictCut c17573 := physical c17573 f17573 t17573 check17573
theorem check17577 : FifthStrict.CornerKernel.rawCheck f17577 t17577 c17577.box = true := check_of_batch batchCheckOK 16 rfl
theorem area17577 : StrictCut c17577 := physical c17577 f17577 t17577 check17577
theorem check17584 : FifthStrict.CornerKernel.rawCheck f17584 t17584 c17584.box = true := check_of_batch batchCheckOK 17 rfl
theorem area17584 : StrictCut c17584 := physical c17584 f17584 t17584 check17584
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17425
  · exact area17429
  · exact area17440
  · exact area17441
  · exact area17443
  · exact area17444
  · exact area17445
  · exact area17447
  · exact area17451
  · exact area17469
  · exact area17473
  · exact area17513
  · exact area17528
  · exact area17536
  · exact area17572
  · exact area17573
  · exact area17577
  · exact area17584
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0643
