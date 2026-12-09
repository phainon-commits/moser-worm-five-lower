import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0409
def c3454 : Cut := ⟨3454,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f3454 : AnnotatedLeaf := [⟨⟨5693434003617558,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9366292293848700,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨7512185187130210,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨49485682553331466,[2, 7, 10, 1, 8, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩]
def t3454 : CornerProof.Search := .done
def c3463 : Cut := ⟨3463,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f3463 : AnnotatedLeaf := [⟨⟨14237607444087077,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1340506877437963,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31817036844400167,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24662442872002727,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3463 : CornerProof.Search := .done
def c3466 : Cut := ⟨3466,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f3466 : AnnotatedLeaf := [⟨⟨17836908189402798,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨28511328136693332,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4629931937986513,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21079425773845291,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t3466 : CornerProof.Search := .done
def c3488 : Cut := ⟨3488,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f3488 : AnnotatedLeaf := [⟨⟨8787372008475352,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨67335011449611,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14314529444440253,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨48888357573562718,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3488 : CornerProof.Search := .done
def c3495 : Cut := ⟨3495,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3495 : AnnotatedLeaf := [⟨⟨26239620729090823,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9693453360753018,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨7931209816304746,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨28193310131779347,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t3495 : CornerProof.Search := .done
def c3502 : Cut := ⟨3502,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3502 : AnnotatedLeaf := [⟨⟨24754846839711139,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4422991818916223,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7378251297368098,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35501504081932474,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t3502 : CornerProof.Search := .done
def c3503 : Cut := ⟨3503,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3503 : AnnotatedLeaf := [⟨⟨13382996078790942,[9, 6, 2, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22587767015000808,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7904451372900708,[2, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28182379571235476,[9, 6, 2, 7, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t3503 : CornerProof.Search := .done
def c3511 : Cut := ⟨3511,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3511 : AnnotatedLeaf := [⟨⟨8528277238466099,[9, 6, 2, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3654252079047574,[9, 6, 2, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21101150612943417,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38773914107470844,[9, 6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t3511 : CornerProof.Search := .done
def c3516 : Cut := ⟨3516,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3516 : AnnotatedLeaf := [⟨⟨24754846839711139,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4422991818916223,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7378251297368098,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35501504081932474,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t3516 : CornerProof.Search := .done
def c3517 : Cut := ⟨3517,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3517 : AnnotatedLeaf := [⟨⟨24754846839711139,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨4422991818916223,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨7378251297368098,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35501504081932474,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t3517 : CornerProof.Search := .done
def c3527 : Cut := ⟨3527,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3527 : AnnotatedLeaf := [⟨⟨8528277238466099,[9, 6, 2, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3654252079047574,[9, 6, 2, 1, 5, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨21101150612943417,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38773914107470844,[9, 6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3527 : CornerProof.Search := .done
def c3533 : Cut := ⟨3533,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3533 : AnnotatedLeaf := [⟨⟨24754846839711139,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4422991818916223,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7378251297368098,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35501504081932474,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t3533 : CornerProof.Search := .done
def c3535 : Cut := ⟨3535,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8178472071470187,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3535 : AnnotatedLeaf := [⟨⟨18165593139999284,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15273913820806703,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨18945149013732141,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19672938063389805,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t3535 : CornerProof.Search := .done
def c3539 : Cut := ⟨3539,[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-11558711371827934,-11218749272656524),(-8610882487532389,-6908762500750427),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f3539 : AnnotatedLeaf := [⟨⟨1160905703359937,[9, 6, 2, 7, 1, 11, 5, 4, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16123037354538546,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨698458439048548,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨54075192540980904,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t3539 : CornerProof.Search := .done
def c3540 : Cut := ⟨3540,[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-11218749272656524,-10878787173485114),(-8610882487532389,-6735074155505465),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f3540 : AnnotatedLeaf := [⟨⟨1160905703359937,[9, 6, 2, 7, 1, 11, 5, 4, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16123037354538546,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨698458439048548,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨54075192540980904,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t3540 : CornerProof.Search := .done
def c3542 : Cut := ⟨3542,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,1768559438007110),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3542 : AnnotatedLeaf := [⟨⟨5158571096704485,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22431472625342307,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16420430070242355,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨28047120245638787,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t3542 : CornerProof.Search := .done
def c3553 : Cut := ⟨3553,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3553 : AnnotatedLeaf := [⟨⟨28021943914731218,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6743674582898187,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14294138629928326,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22997836910370203,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3553 : CornerProof.Search := .done
def c3556 : Cut := ⟨3556,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,1768559438007110),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3556 : AnnotatedLeaf := [⟨⟨1330986123710514,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨16745424790912540,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨42030025539917693,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11951157583387187,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t3556 : CornerProof.Search := .done
def cuts : List Cut := [c3454,c3463,c3466,c3488,c3495,c3502,c3503,c3511,c3516,c3517,c3527,c3533,c3535,c3539,c3540,c3542,c3553,c3556]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3454,t3454,c3454.box),(f3463,t3463,c3463.box),(f3466,t3466,c3466.box),(f3488,t3488,c3488.box),(f3495,t3495,c3495.box),(f3502,t3502,c3502.box),(f3503,t3503,c3503.box),(f3511,t3511,c3511.box),(f3516,t3516,c3516.box),(f3517,t3517,c3517.box),(f3527,t3527,c3527.box),(f3533,t3533,c3533.box),(f3535,t3535,c3535.box),(f3539,t3539,c3539.box),(f3540,t3540,c3540.box),(f3542,t3542,c3542.box),(f3553,t3553,c3553.box),(f3556,t3556,c3556.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3454 : FifthStrict.CornerKernel.rawCheck f3454 t3454 c3454.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3454 : StrictCut c3454 := physical c3454 f3454 t3454 check3454
theorem check3463 : FifthStrict.CornerKernel.rawCheck f3463 t3463 c3463.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3463 : StrictCut c3463 := physical c3463 f3463 t3463 check3463
theorem check3466 : FifthStrict.CornerKernel.rawCheck f3466 t3466 c3466.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3466 : StrictCut c3466 := physical c3466 f3466 t3466 check3466
theorem check3488 : FifthStrict.CornerKernel.rawCheck f3488 t3488 c3488.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3488 : StrictCut c3488 := physical c3488 f3488 t3488 check3488
theorem check3495 : FifthStrict.CornerKernel.rawCheck f3495 t3495 c3495.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3495 : StrictCut c3495 := physical c3495 f3495 t3495 check3495
theorem check3502 : FifthStrict.CornerKernel.rawCheck f3502 t3502 c3502.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3502 : StrictCut c3502 := physical c3502 f3502 t3502 check3502
theorem check3503 : FifthStrict.CornerKernel.rawCheck f3503 t3503 c3503.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3503 : StrictCut c3503 := physical c3503 f3503 t3503 check3503
theorem check3511 : FifthStrict.CornerKernel.rawCheck f3511 t3511 c3511.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3511 : StrictCut c3511 := physical c3511 f3511 t3511 check3511
theorem check3516 : FifthStrict.CornerKernel.rawCheck f3516 t3516 c3516.box = true := check_of_batch batchCheckOK 8 rfl
theorem area3516 : StrictCut c3516 := physical c3516 f3516 t3516 check3516
theorem check3517 : FifthStrict.CornerKernel.rawCheck f3517 t3517 c3517.box = true := check_of_batch batchCheckOK 9 rfl
theorem area3517 : StrictCut c3517 := physical c3517 f3517 t3517 check3517
theorem check3527 : FifthStrict.CornerKernel.rawCheck f3527 t3527 c3527.box = true := check_of_batch batchCheckOK 10 rfl
theorem area3527 : StrictCut c3527 := physical c3527 f3527 t3527 check3527
theorem check3533 : FifthStrict.CornerKernel.rawCheck f3533 t3533 c3533.box = true := check_of_batch batchCheckOK 11 rfl
theorem area3533 : StrictCut c3533 := physical c3533 f3533 t3533 check3533
theorem check3535 : FifthStrict.CornerKernel.rawCheck f3535 t3535 c3535.box = true := check_of_batch batchCheckOK 12 rfl
theorem area3535 : StrictCut c3535 := physical c3535 f3535 t3535 check3535
theorem check3539 : FifthStrict.CornerKernel.rawCheck f3539 t3539 c3539.box = true := check_of_batch batchCheckOK 13 rfl
theorem area3539 : StrictCut c3539 := physical c3539 f3539 t3539 check3539
theorem check3540 : FifthStrict.CornerKernel.rawCheck f3540 t3540 c3540.box = true := check_of_batch batchCheckOK 14 rfl
theorem area3540 : StrictCut c3540 := physical c3540 f3540 t3540 check3540
theorem check3542 : FifthStrict.CornerKernel.rawCheck f3542 t3542 c3542.box = true := check_of_batch batchCheckOK 15 rfl
theorem area3542 : StrictCut c3542 := physical c3542 f3542 t3542 check3542
theorem check3553 : FifthStrict.CornerKernel.rawCheck f3553 t3553 c3553.box = true := check_of_batch batchCheckOK 16 rfl
theorem area3553 : StrictCut c3553 := physical c3553 f3553 t3553 check3553
theorem check3556 : FifthStrict.CornerKernel.rawCheck f3556 t3556 c3556.box = true := check_of_batch batchCheckOK 17 rfl
theorem area3556 : StrictCut c3556 := physical c3556 f3556 t3556 check3556
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3454
  · exact area3463
  · exact area3466
  · exact area3488
  · exact area3495
  · exact area3502
  · exact area3503
  · exact area3511
  · exact area3516
  · exact area3517
  · exact area3527
  · exact area3533
  · exact area3535
  · exact area3539
  · exact area3540
  · exact area3542
  · exact area3553
  · exact area3556
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0409
