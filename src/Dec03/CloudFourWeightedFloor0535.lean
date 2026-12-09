import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0535
def c27990 : Cut := ⟨27990,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f27990 : AnnotatedLeaf := [⟨⟨20129201200403224,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21947596131170953,[2, 10, 1, 8, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨7787532025755911,[2, 10, 1, 4, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨22193264680597846,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27990 : CornerProof.Search := .done
def c27995 : Cut := ⟨27995,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f27995 : AnnotatedLeaf := [⟨⟨40617611380582965,[2, 7, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15498515251752698,[2, 10, 1, 5, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨14007233767513081,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1934233638079191,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t27995 : CornerProof.Search := .done
def c28003 : Cut := ⟨28003,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2252311422602917),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f28003 : AnnotatedLeaf := [⟨⟨19992521851628924,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16313520507390860,[2, 7, 10, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10187100635765113,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25564451043143036,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28003 : CornerProof.Search := .done
def c28004 : Cut := ⟨28004,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f28004 : AnnotatedLeaf := [⟨⟨12537653377004362,[2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17977392557407664,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17069110474761378,[2, 10, 1, 11, 8, 4, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨24473437628754530,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28004 : CornerProof.Search := .done
def c28006 : Cut := ⟨28006,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2690900777353873,-2152720621883098),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f28006 : AnnotatedLeaf := [⟨⟨11202584518333015,[2, 7, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨47891711743936686,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5591810380520523,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨7371487395137710,[2, 7, 10, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t28006 : CornerProof.Search := .done
def c28007 : Cut := ⟨28007,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-7479166181771017),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f28007 : AnnotatedLeaf := [⟨⟨11435471719104827,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨42273670279758437,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9321822742321727,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9026629296742943,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28007 : CornerProof.Search := .done
def c28008 : Cut := ⟨28008,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f28008 : AnnotatedLeaf := [⟨⟨10026484835115324,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18347830470258499,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18801643000556282,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24881635731997828,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t28008 : CornerProof.Search := .done
def c28009 : Cut := ⟨28009,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f28009 : AnnotatedLeaf := [⟨⟨20129201200403224,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21947596131170953,[2, 10, 1, 8, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨7787532025755911,[2, 10, 1, 4, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨22193264680597846,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28009 : CornerProof.Search := .done
def c28010 : Cut := ⟨28010,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f28010 : AnnotatedLeaf := [⟨⟨19328643852657636,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨18376162363312708,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨2226072082079570,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨32126715739878020,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 8 .terminal)⟩]
def t28010 : CornerProof.Search := .done
def c28011 : Cut := ⟨28011,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(2652839157010665,3537118876014220),(-1359848396685640,-1019886297514230),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3250913663242197),(-2039772595028460,-1699810495857050),(-538180155470775,0)]⟩
def f28011 : AnnotatedLeaf := [⟨⟨19328643852657636,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨18376162363312708,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨2226072082079570,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨32126715739878020,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 8 .terminal)⟩]
def t28011 : CornerProof.Search := .done
def c28031 : Cut := ⟨28031,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f28031 : AnnotatedLeaf := [⟨⟨20529692861024890,[2, 7, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8058956417309113,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31618712543775508,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11850232215818423,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t28031 : CornerProof.Search := .done
def c28033 : Cut := ⟨28033,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1699810495857050),(-1076360310941549,-538180155470775)]⟩
def f28033 : AnnotatedLeaf := [⟨⟨20359210461364961,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23534461125676292,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23379399668645196,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4784522782241486,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t28033 : CornerProof.Search := .done
def c28060 : Cut := ⟨28060,[(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f28060 : AnnotatedLeaf := [⟨⟨8285970769076075,[5, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6123747333644221,[0, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1734004969474590,[4, 12, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨55913870965733047,[9, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t28060 : CornerProof.Search := .done
def c28062 : Cut := ⟨28062,[(0,4716158501352293),(313035020527258482,314803579965265592),(0,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-16318180760227671,-10878787173485114),(12916323731298582,14692654393028325),(-5439393586742557,0),(0,4305441243766194)]⟩
def f28062 : AnnotatedLeaf := [⟨⟨4846843963804376,[5, 2, 10, 1]⟩,.terminal⟩,⟨⟨121548551184576,[2, 10, 1, 8, 5, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14154059920545892,[2, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨52935141602393090,[2, 7, 10, 1, 11, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t28062 : CornerProof.Search := .done
def c28095 : Cut := ⟨28095,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-6799241983428197),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]⟩
def f28095 : AnnotatedLeaf := [⟨⟨8374702121800439,[2, 7, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨346893328149117,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26665218486164329,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36670780101814049,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t28095 : CornerProof.Search := .done
def c28123 : Cut := ⟨28123,[(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f28123 : AnnotatedLeaf := [⟨⟨26226413345145645,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2574330255691690,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13641909201314881,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨29614941235775718,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩]
def t28123 : CornerProof.Search := .done
def c28134 : Cut := ⟨28134,[(61310060517579817,66026219018932111),(318340698841279812,339563412097365133),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,0),(-4305441243766195,0),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f28134 : AnnotatedLeaf := [⟨⟨1129199352016026,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15034518245228782,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18819342939725383,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨37074533500957743,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t28134 : CornerProof.Search := .done
def c28139 : Cut := ⟨28139,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f28139 : AnnotatedLeaf := [⟨⟨11766395787378447,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨17259367870225499,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨9089031173179788,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33942799207144200,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t28139 : CornerProof.Search := .done
def cuts : List Cut := [c27990,c27995,c28003,c28004,c28006,c28007,c28008,c28009,c28010,c28011,c28031,c28033,c28060,c28062,c28095,c28123,c28134,c28139]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27990,t27990,c27990.box),(f27995,t27995,c27995.box),(f28003,t28003,c28003.box),(f28004,t28004,c28004.box),(f28006,t28006,c28006.box),(f28007,t28007,c28007.box),(f28008,t28008,c28008.box),(f28009,t28009,c28009.box),(f28010,t28010,c28010.box),(f28011,t28011,c28011.box),(f28031,t28031,c28031.box),(f28033,t28033,c28033.box),(f28060,t28060,c28060.box),(f28062,t28062,c28062.box),(f28095,t28095,c28095.box),(f28123,t28123,c28123.box),(f28134,t28134,c28134.box),(f28139,t28139,c28139.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27990 : FifthStrict.CornerKernel.rawCheck f27990 t27990 c27990.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27990 : StrictCut c27990 := physical c27990 f27990 t27990 check27990
theorem check27995 : FifthStrict.CornerKernel.rawCheck f27995 t27995 c27995.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27995 : StrictCut c27995 := physical c27995 f27995 t27995 check27995
theorem check28003 : FifthStrict.CornerKernel.rawCheck f28003 t28003 c28003.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28003 : StrictCut c28003 := physical c28003 f28003 t28003 check28003
theorem check28004 : FifthStrict.CornerKernel.rawCheck f28004 t28004 c28004.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28004 : StrictCut c28004 := physical c28004 f28004 t28004 check28004
theorem check28006 : FifthStrict.CornerKernel.rawCheck f28006 t28006 c28006.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28006 : StrictCut c28006 := physical c28006 f28006 t28006 check28006
theorem check28007 : FifthStrict.CornerKernel.rawCheck f28007 t28007 c28007.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28007 : StrictCut c28007 := physical c28007 f28007 t28007 check28007
theorem check28008 : FifthStrict.CornerKernel.rawCheck f28008 t28008 c28008.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28008 : StrictCut c28008 := physical c28008 f28008 t28008 check28008
theorem check28009 : FifthStrict.CornerKernel.rawCheck f28009 t28009 c28009.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28009 : StrictCut c28009 := physical c28009 f28009 t28009 check28009
theorem check28010 : FifthStrict.CornerKernel.rawCheck f28010 t28010 c28010.box = true := check_of_batch batchCheckOK 8 rfl
theorem area28010 : StrictCut c28010 := physical c28010 f28010 t28010 check28010
theorem check28011 : FifthStrict.CornerKernel.rawCheck f28011 t28011 c28011.box = true := check_of_batch batchCheckOK 9 rfl
theorem area28011 : StrictCut c28011 := physical c28011 f28011 t28011 check28011
theorem check28031 : FifthStrict.CornerKernel.rawCheck f28031 t28031 c28031.box = true := check_of_batch batchCheckOK 10 rfl
theorem area28031 : StrictCut c28031 := physical c28031 f28031 t28031 check28031
theorem check28033 : FifthStrict.CornerKernel.rawCheck f28033 t28033 c28033.box = true := check_of_batch batchCheckOK 11 rfl
theorem area28033 : StrictCut c28033 := physical c28033 f28033 t28033 check28033
theorem check28060 : FifthStrict.CornerKernel.rawCheck f28060 t28060 c28060.box = true := check_of_batch batchCheckOK 12 rfl
theorem area28060 : StrictCut c28060 := physical c28060 f28060 t28060 check28060
theorem check28062 : FifthStrict.CornerKernel.rawCheck f28062 t28062 c28062.box = true := check_of_batch batchCheckOK 13 rfl
theorem area28062 : StrictCut c28062 := physical c28062 f28062 t28062 check28062
theorem check28095 : FifthStrict.CornerKernel.rawCheck f28095 t28095 c28095.box = true := check_of_batch batchCheckOK 14 rfl
theorem area28095 : StrictCut c28095 := physical c28095 f28095 t28095 check28095
theorem check28123 : FifthStrict.CornerKernel.rawCheck f28123 t28123 c28123.box = true := check_of_batch batchCheckOK 15 rfl
theorem area28123 : StrictCut c28123 := physical c28123 f28123 t28123 check28123
theorem check28134 : FifthStrict.CornerKernel.rawCheck f28134 t28134 c28134.box = true := check_of_batch batchCheckOK 16 rfl
theorem area28134 : StrictCut c28134 := physical c28134 f28134 t28134 check28134
theorem check28139 : FifthStrict.CornerKernel.rawCheck f28139 t28139 c28139.box = true := check_of_batch batchCheckOK 17 rfl
theorem area28139 : StrictCut c28139 := physical c28139 f28139 t28139 check28139
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27990
  · exact area27995
  · exact area28003
  · exact area28004
  · exact area28006
  · exact area28007
  · exact area28008
  · exact area28009
  · exact area28010
  · exact area28011
  · exact area28031
  · exact area28033
  · exact area28060
  · exact area28062
  · exact area28095
  · exact area28123
  · exact area28134
  · exact area28139
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0535
