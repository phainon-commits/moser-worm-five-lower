import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0698
def c32747 : Cut := ⟨32747,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]⟩
def f32747 : AnnotatedLeaf := [⟨⟨3564497644406844,[4, 0, 9, 2, 7, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨33944978122785335,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨12406704311393977,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15889949884902500,[5, 0, 9, 2, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨6251464074439278,[5, 0, 9, 2, 10, 1]⟩,.terminal⟩]
def t32747 : CornerProof.Search := .done
def c32783 : Cut := ⟨32783,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f32783 : AnnotatedLeaf := [⟨⟨5286421228609167,[2, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8613713062555099,[9, 6, 2, 1, 5, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨15290950629228823,[2, 7, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28603248579246251,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14263260538288593,[4, 0, 9, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t32783 : CornerProof.Search := .done
def c32805 : Cut := ⟨32805,[(58951981266903670,60131020892241743),(334257733783343802,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f32805 : AnnotatedLeaf := [⟨⟨24581920769032678,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19787834709504651,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9619632176414097,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1201542223270292,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16866664159706215,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩]
def t32805 : CornerProof.Search := .done
def c32806 : Cut := ⟨32806,[(58951981266903670,60131020892241743),(334257733783343802,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f32806 : AnnotatedLeaf := [⟨⟨3707545162383883,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31116251913627627,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19420942011936196,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12071314137919904,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5741540812060324,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32806 : CornerProof.Search := .done
def c32823 : Cut := ⟨32823,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f32823 : AnnotatedLeaf := [⟨⟨3879826507340115,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30117713629015600,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨19676502248163704,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨7634273233399800,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10749278420008715,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t32823 : CornerProof.Search := .done
def c32828 : Cut := ⟨32828,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f32828 : AnnotatedLeaf := [⟨⟨3879826507340115,[0, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨30117713629015600,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨19676502248163704,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨7634273233399800,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨10749278420008715,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t32828 : CornerProof.Search := .done
def c32836 : Cut := ⟨32836,[(60131020892241743,61310060517579817),(334257733783343802,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f32836 : AnnotatedLeaf := [⟨⟨71459732180195,[2, 7, 10, 1, 8, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨15079374818093333,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨15439559673865904,[2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨24111804967329111,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17355394846459391,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32836 : CornerProof.Search := .done
def c32918 : Cut := ⟨32918,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(0,1076360310941548)]⟩
def f32918 : AnnotatedLeaf := [⟨⟨35247256354050591,[2, 7, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2717376541560633,[2, 10, 1, 11, 5, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3219446475433250,[2, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7400665907636423,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23472848759247035,[4, 0, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t32918 : CornerProof.Search := .done
def c32921 : Cut := ⟨32921,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(1076360310941548,1614540466412322)]⟩
def f32921 : AnnotatedLeaf := [⟨⟨22012447461401930,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28560517604744977,[12, 0, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨3343834308654708,[0, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6639478227799108,[0, 2, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨11501316435327211,[12, 0, 2, 7, 1, 8, 4]⟩,.terminal⟩]
def t32921 : CornerProof.Search := .done
def c32926 : Cut := ⟨32926,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1326419578505332,1768559438007110),(-5439393586742557,-4759469388399738),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(0,538180155470774)]⟩
def f32926 : AnnotatedLeaf := [⟨⟨21182252104652602,[2, 7, 1, 11, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9017779255100798,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12943672758770113,[2, 7, 10, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11955222856670025,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨16958667062734395,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.rotate 4 .terminal)⟩]
def t32926 : CornerProof.Search := .done
def c32951 : Cut := ⟨32951,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,7516377611530217),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f32951 : AnnotatedLeaf := [⟨⟨8150429337390422,[0, 9, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨11927252248465070,[0, 9, 2, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨13753040935073648,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20296423797438739,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17930447719560054,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32951 : CornerProof.Search := .done
def c32962 : Cut := ⟨32962,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,1768559438007110),(-13598483966856393,-12238635570170754),(-4843621399236970,-4305441243766195),(-14958332363542032,-13598483966856393),(-6458161865649292,-4405813148805385),(-4079545190056918,-1359848396685640),(0,1076360310941548)]⟩
def f32962 : AnnotatedLeaf := [⟨⟨3303336139365542,[0, 6, 2, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13100733021557289,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5030662232829940,[6, 2, 7, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨15625750588137199,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34997112056037964,[0, 6, 2, 7, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t32962 : CornerProof.Search := .done
def c32963 : Cut := ⟨32963,[(70742377520284405,75458536021636699),(338679132378361577,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f32963 : AnnotatedLeaf := [⟨⟨6571341503625566,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7794173285968010,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30248769675208774,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25454477607813479,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1988831965312105,[0, 9, 6, 2, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t32963 : CornerProof.Search := .done
def c32971 : Cut := ⟨32971,[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,2152720621883097)]⟩
def f32971 : AnnotatedLeaf := [⟨⟨3939882837033432,[4, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16171518768548137,[4, 6, 2, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14713363673497231,[4, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34283257215684978,[2, 7, 10, 1, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2949571543164156,[4, 0, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t32971 : CornerProof.Search := .done
def c32975 : Cut := ⟨32975,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f32975 : AnnotatedLeaf := [⟨⟨7919708279305998,[0, 2, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨8830758237346187,[0, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨30491696793470494,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨11832493353698310,[2, 1, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨12982937374106945,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32975 : CornerProof.Search := .done
def c32982 : Cut := ⟨32982,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f32982 : AnnotatedLeaf := [⟨⟨13189588334818957,[2, 7, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6192262576427760,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨21123562800699341,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18303181225395177,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13248999100586699,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32982 : CornerProof.Search := .done
def c32985 : Cut := ⟨32985,[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f32985 : AnnotatedLeaf := [⟨⟨18855854936114110,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4286058899605437,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8389580709542998,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4020857698427884,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨36505241794237505,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32985 : CornerProof.Search := .done
def c32991 : Cut := ⟨32991,[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-3229080932824647,-2690900777353873),(-4079545190056918,-1359848396685640),(-6424051962359558,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f32991 : AnnotatedLeaf := [⟨⟨15055000745394250,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30326922302569072,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨5873824852155727,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5572415358528670,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15229430779280215,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32991 : CornerProof.Search := .done
def cuts : List Cut := [c32747,c32783,c32805,c32806,c32823,c32828,c32836,c32918,c32921,c32926,c32951,c32962,c32963,c32971,c32975,c32982,c32985,c32991]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32747,t32747,c32747.box),(f32783,t32783,c32783.box),(f32805,t32805,c32805.box),(f32806,t32806,c32806.box),(f32823,t32823,c32823.box),(f32828,t32828,c32828.box),(f32836,t32836,c32836.box),(f32918,t32918,c32918.box),(f32921,t32921,c32921.box),(f32926,t32926,c32926.box),(f32951,t32951,c32951.box),(f32962,t32962,c32962.box),(f32963,t32963,c32963.box),(f32971,t32971,c32971.box),(f32975,t32975,c32975.box),(f32982,t32982,c32982.box),(f32985,t32985,c32985.box),(f32991,t32991,c32991.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32747 : FifthStrict.CornerKernel.rawCheck f32747 t32747 c32747.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32747 : StrictCut c32747 := physical c32747 f32747 t32747 check32747
theorem check32783 : FifthStrict.CornerKernel.rawCheck f32783 t32783 c32783.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32783 : StrictCut c32783 := physical c32783 f32783 t32783 check32783
theorem check32805 : FifthStrict.CornerKernel.rawCheck f32805 t32805 c32805.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32805 : StrictCut c32805 := physical c32805 f32805 t32805 check32805
theorem check32806 : FifthStrict.CornerKernel.rawCheck f32806 t32806 c32806.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32806 : StrictCut c32806 := physical c32806 f32806 t32806 check32806
theorem check32823 : FifthStrict.CornerKernel.rawCheck f32823 t32823 c32823.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32823 : StrictCut c32823 := physical c32823 f32823 t32823 check32823
theorem check32828 : FifthStrict.CornerKernel.rawCheck f32828 t32828 c32828.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32828 : StrictCut c32828 := physical c32828 f32828 t32828 check32828
theorem check32836 : FifthStrict.CornerKernel.rawCheck f32836 t32836 c32836.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32836 : StrictCut c32836 := physical c32836 f32836 t32836 check32836
theorem check32918 : FifthStrict.CornerKernel.rawCheck f32918 t32918 c32918.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32918 : StrictCut c32918 := physical c32918 f32918 t32918 check32918
theorem check32921 : FifthStrict.CornerKernel.rawCheck f32921 t32921 c32921.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32921 : StrictCut c32921 := physical c32921 f32921 t32921 check32921
theorem check32926 : FifthStrict.CornerKernel.rawCheck f32926 t32926 c32926.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32926 : StrictCut c32926 := physical c32926 f32926 t32926 check32926
theorem check32951 : FifthStrict.CornerKernel.rawCheck f32951 t32951 c32951.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32951 : StrictCut c32951 := physical c32951 f32951 t32951 check32951
theorem check32962 : FifthStrict.CornerKernel.rawCheck f32962 t32962 c32962.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32962 : StrictCut c32962 := physical c32962 f32962 t32962 check32962
theorem check32963 : FifthStrict.CornerKernel.rawCheck f32963 t32963 c32963.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32963 : StrictCut c32963 := physical c32963 f32963 t32963 check32963
theorem check32971 : FifthStrict.CornerKernel.rawCheck f32971 t32971 c32971.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32971 : StrictCut c32971 := physical c32971 f32971 t32971 check32971
theorem check32975 : FifthStrict.CornerKernel.rawCheck f32975 t32975 c32975.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32975 : StrictCut c32975 := physical c32975 f32975 t32975 check32975
theorem check32982 : FifthStrict.CornerKernel.rawCheck f32982 t32982 c32982.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32982 : StrictCut c32982 := physical c32982 f32982 t32982 check32982
theorem check32985 : FifthStrict.CornerKernel.rawCheck f32985 t32985 c32985.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32985 : StrictCut c32985 := physical c32985 f32985 t32985 check32985
theorem check32991 : FifthStrict.CornerKernel.rawCheck f32991 t32991 c32991.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32991 : StrictCut c32991 := physical c32991 f32991 t32991 check32991
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32747
  · exact area32783
  · exact area32805
  · exact area32806
  · exact area32823
  · exact area32828
  · exact area32836
  · exact area32918
  · exact area32921
  · exact area32926
  · exact area32951
  · exact area32962
  · exact area32963
  · exact area32971
  · exact area32975
  · exact area32982
  · exact area32985
  · exact area32991
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0698
