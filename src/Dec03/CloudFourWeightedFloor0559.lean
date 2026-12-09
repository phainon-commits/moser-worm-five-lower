import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0559
def c31048 : Cut := ⟨31048,[(60131020892241743,60720540704910780),(332489174345336692,336026293221350912),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-2690900777353873,-2421810699618486),(-7479166181771017,-6119317785085377),(-3767261088295421,-3229080932824647),(-2039772595028460,-1699810495857050),(-807270233206162,-538180155470775)]⟩
def f31048 : AnnotatedLeaf := [⟨⟨9742371911686906,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24852389741158044,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨27010145173409515,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10452687211673470,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩]
def t31048 : CornerProof.Search := .done
def c31049 : Cut := ⟨31049,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-2152720621883098,-1614540466412324),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f31049 : AnnotatedLeaf := [⟨⟨13287627564946736,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26459283332321795,[2, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17544645380686485,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨14766037759972918,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t31049 : CornerProof.Search := .done
def c31055 : Cut := ⟨31055,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f31055 : AnnotatedLeaf := [⟨⟨6654439401934015,[4, 0, 6, 2, 10, 1, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨25012437847229612,[4, 0, 6, 2, 10, 1, 3, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨33175813996864041,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7214902791900266,[4, 12, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩]
def t31055 : CornerProof.Search := .done
def c31058 : Cut := ⟨31058,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f31058 : AnnotatedLeaf := [⟨⟨17784880426994713,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18466556506896505,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2346735403253106,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33459421700783610,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31058 : CornerProof.Search := .done
def c31060 : Cut := ⟨31060,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f31060 : AnnotatedLeaf := [⟨⟨25510580281437123,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4078142336787390,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27124230188044731,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15344641231658691,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31060 : CornerProof.Search := .done
def c31063 : Cut := ⟨31063,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f31063 : AnnotatedLeaf := [⟨⟨11112702708091558,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26056174684987416,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨14864414996324404,[4, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨20024301648524555,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31063 : CornerProof.Search := .done
def c31074 : Cut := ⟨31074,[(61310060517579817,62489100142917890),(334257733783343802,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]⟩
def f31074 : AnnotatedLeaf := [⟨⟨15240030250419843,[0, 9, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨14225307501015179,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17212984324885690,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨25379271961607222,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31074 : CornerProof.Search := .done
def c31081 : Cut := ⟨31081,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f31081 : AnnotatedLeaf := [⟨⟨20628366564215697,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24218376635701732,[4, 0, 6, 2, 10, 1, 11, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨3145376309574397,[0, 6, 2, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨24065474528436109,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t31081 : CornerProof.Search := .done
def c31117 : Cut := ⟨31117,[(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f31117 : AnnotatedLeaf := [⟨⟨12050957927590470,[5, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨10347985859759010,[0, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29244309296289399,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20414340954289055,[2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t31117 : CornerProof.Search := .done
def c31142 : Cut := ⟨31142,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f31142 : AnnotatedLeaf := [⟨⟨27339016842940584,[0, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22714093921170946,[0, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21889663388941864,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨114819884874540,[0, 9, 2, 10, 1, 3, 5, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def t31142 : CornerProof.Search := .done
def c31172 : Cut := ⟨31172,[(9432317002704587,14148475504056880),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-17678029156913310,-14958332363542032),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]⟩
def f31172 : AnnotatedLeaf := [⟨⟨9181675703073622,[4, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨2257376353145219,[9, 7, 1, 11, 4, 6, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14837274287330096,[2, 7, 10, 1, 11, 4, 6, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨45781267694378997,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t31172 : CornerProof.Search := .done
def c31180 : Cut := ⟨31180,[(16506554754733027,17685594380071100),(261746796825052290,265283915701066510),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,4843621399236968),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f31180 : AnnotatedLeaf := [⟨⟨38755311901883115,[0, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1058907024916839,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨2271808117879353,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨29971566993248627,[0, 2, 10, 1, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t31180 : CornerProof.Search := .done
def c31200 : Cut := ⟨31200,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4541353483190727),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f31200 : AnnotatedLeaf := [⟨⟨4461346423320941,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨50525652770477544,[2, 7, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11416812261013517,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5653782583115931,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31200 : CornerProof.Search := .done
def c31202 : Cut := ⟨31202,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f31202 : AnnotatedLeaf := [⟨⟨23702568033634157,[2, 7, 1, 11, 4, 12, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨5351429273469,[0, 2, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨18005839634571507,[2, 1, 5, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨30343834940448802,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t31202 : CornerProof.Search := .done
def c31207 : Cut := ⟨31207,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(0,1359848396685639),(-1076360310941549,0)]⟩
def f31207 : AnnotatedLeaf := [⟨⟨15756567979578919,[2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17339499229445000,[0, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15167670086544549,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23793856742359465,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t31207 : CornerProof.Search := .done
def c31213 : Cut := ⟨31213,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(-4079545190056918,-1359848396685640),(-7534522176590841,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f31213 : AnnotatedLeaf := [⟨⟨4062820082048759,[2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14220250066720033,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨17550787587546923,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨36223736301612219,[2, 7, 10, 1, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t31213 : CornerProof.Search := .done
def c31218 : Cut := ⟨31218,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31218 : AnnotatedLeaf := [⟨⟨10157911113226665,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨342693739510992,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨2012383053174679,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨59544606132015597,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31218 : CornerProof.Search := .done
def c31223 : Cut := ⟨31223,[(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-679924198342820,-339962099171410),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f31223 : AnnotatedLeaf := [⟨⟨3435321800579399,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13565399443129817,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24367840298695053,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30689032495523665,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31223 : CornerProof.Search := .done
def cuts : List Cut := [c31048,c31049,c31055,c31058,c31060,c31063,c31074,c31081,c31117,c31142,c31172,c31180,c31200,c31202,c31207,c31213,c31218,c31223]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31048,t31048,c31048.box),(f31049,t31049,c31049.box),(f31055,t31055,c31055.box),(f31058,t31058,c31058.box),(f31060,t31060,c31060.box),(f31063,t31063,c31063.box),(f31074,t31074,c31074.box),(f31081,t31081,c31081.box),(f31117,t31117,c31117.box),(f31142,t31142,c31142.box),(f31172,t31172,c31172.box),(f31180,t31180,c31180.box),(f31200,t31200,c31200.box),(f31202,t31202,c31202.box),(f31207,t31207,c31207.box),(f31213,t31213,c31213.box),(f31218,t31218,c31218.box),(f31223,t31223,c31223.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31048 : FifthStrict.CornerKernel.rawCheck f31048 t31048 c31048.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31048 : StrictCut c31048 := physical c31048 f31048 t31048 check31048
theorem check31049 : FifthStrict.CornerKernel.rawCheck f31049 t31049 c31049.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31049 : StrictCut c31049 := physical c31049 f31049 t31049 check31049
theorem check31055 : FifthStrict.CornerKernel.rawCheck f31055 t31055 c31055.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31055 : StrictCut c31055 := physical c31055 f31055 t31055 check31055
theorem check31058 : FifthStrict.CornerKernel.rawCheck f31058 t31058 c31058.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31058 : StrictCut c31058 := physical c31058 f31058 t31058 check31058
theorem check31060 : FifthStrict.CornerKernel.rawCheck f31060 t31060 c31060.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31060 : StrictCut c31060 := physical c31060 f31060 t31060 check31060
theorem check31063 : FifthStrict.CornerKernel.rawCheck f31063 t31063 c31063.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31063 : StrictCut c31063 := physical c31063 f31063 t31063 check31063
theorem check31074 : FifthStrict.CornerKernel.rawCheck f31074 t31074 c31074.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31074 : StrictCut c31074 := physical c31074 f31074 t31074 check31074
theorem check31081 : FifthStrict.CornerKernel.rawCheck f31081 t31081 c31081.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31081 : StrictCut c31081 := physical c31081 f31081 t31081 check31081
theorem check31117 : FifthStrict.CornerKernel.rawCheck f31117 t31117 c31117.box = true := check_of_batch batchCheckOK 8 rfl
theorem area31117 : StrictCut c31117 := physical c31117 f31117 t31117 check31117
theorem check31142 : FifthStrict.CornerKernel.rawCheck f31142 t31142 c31142.box = true := check_of_batch batchCheckOK 9 rfl
theorem area31142 : StrictCut c31142 := physical c31142 f31142 t31142 check31142
theorem check31172 : FifthStrict.CornerKernel.rawCheck f31172 t31172 c31172.box = true := check_of_batch batchCheckOK 10 rfl
theorem area31172 : StrictCut c31172 := physical c31172 f31172 t31172 check31172
theorem check31180 : FifthStrict.CornerKernel.rawCheck f31180 t31180 c31180.box = true := check_of_batch batchCheckOK 11 rfl
theorem area31180 : StrictCut c31180 := physical c31180 f31180 t31180 check31180
theorem check31200 : FifthStrict.CornerKernel.rawCheck f31200 t31200 c31200.box = true := check_of_batch batchCheckOK 12 rfl
theorem area31200 : StrictCut c31200 := physical c31200 f31200 t31200 check31200
theorem check31202 : FifthStrict.CornerKernel.rawCheck f31202 t31202 c31202.box = true := check_of_batch batchCheckOK 13 rfl
theorem area31202 : StrictCut c31202 := physical c31202 f31202 t31202 check31202
theorem check31207 : FifthStrict.CornerKernel.rawCheck f31207 t31207 c31207.box = true := check_of_batch batchCheckOK 14 rfl
theorem area31207 : StrictCut c31207 := physical c31207 f31207 t31207 check31207
theorem check31213 : FifthStrict.CornerKernel.rawCheck f31213 t31213 c31213.box = true := check_of_batch batchCheckOK 15 rfl
theorem area31213 : StrictCut c31213 := physical c31213 f31213 t31213 check31213
theorem check31218 : FifthStrict.CornerKernel.rawCheck f31218 t31218 c31218.box = true := check_of_batch batchCheckOK 16 rfl
theorem area31218 : StrictCut c31218 := physical c31218 f31218 t31218 check31218
theorem check31223 : FifthStrict.CornerKernel.rawCheck f31223 t31223 c31223.box = true := check_of_batch batchCheckOK 17 rfl
theorem area31223 : StrictCut c31223 := physical c31223 f31223 t31223 check31223
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31048
  · exact area31049
  · exact area31055
  · exact area31058
  · exact area31060
  · exact area31063
  · exact area31074
  · exact area31081
  · exact area31117
  · exact area31142
  · exact area31172
  · exact area31180
  · exact area31200
  · exact area31202
  · exact area31207
  · exact area31213
  · exact area31218
  · exact area31223
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0559
