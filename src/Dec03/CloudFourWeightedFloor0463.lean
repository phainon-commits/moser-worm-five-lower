import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0463
def c10730 : Cut := ⟨10730,[(60720540704910780,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-679924198342820,0),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f10730 : AnnotatedLeaf := [⟨⟨3217876265182123,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17453624839515805,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34017402163633924,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17368690769596081,[2, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t10730 : CornerProof.Search := .done
def c10733 : Cut := ⟨10733,[(60720540704910780,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-679924198342820,0),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-1076360310941549,-538180155470775)]⟩
def f10733 : AnnotatedLeaf := [⟨⟨3217876265182123,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17453624839515805,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34017402163633924,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17368690769596081,[2, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t10733 : CornerProof.Search := .done
def c10734 : Cut := ⟨10734,[(60720540704910780,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-679924198342820,0),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f10734 : AnnotatedLeaf := [⟨⟨3396664198414744,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29940365406511858,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35976607793272523,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2743956639728809,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t10734 : CornerProof.Search := .done
def c10755 : Cut := ⟨10755,[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(5919981710178516,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,11784462499701201),(-8159090380113836,-5439393586742557),(6542829538643,4305441243766194)]⟩
def f10755 : AnnotatedLeaf := [⟨⟨12536297444183400,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨1447513195770307,[2, 7, 10, 1, 4, 6, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21475764569201905,[5, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36598018828772322,[5, 9, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t10755 : CornerProof.Search := .done
def c10756 : Cut := ⟨10756,[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(5381801554707742,5919981710178516),(-19629715036182096,-16318180760227671),(8610882487532388,11214218876611370),(-7736123472038274,-5439393586742557),(688321520136022,4305441243766194)]⟩
def f10756 : AnnotatedLeaf := [⟨⟨12536297444183400,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨1447513195770307,[2, 7, 10, 1, 4, 6, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21475764569201905,[5, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36598018828772322,[5, 9, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t10756 : CornerProof.Search := .done
def c10758 : Cut := ⟨10758,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12745725215685968),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f10758 : AnnotatedLeaf := [⟨⟨12536297444183400,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1447513195770307,[2, 7, 10, 1, 4, 6, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21475764569201905,[5, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36598018828772322,[5, 9, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t10758 : CornerProof.Search := .done
def c10762 : Cut := ⟨10762,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f10762 : AnnotatedLeaf := [⟨⟨8886091471094602,[9, 2, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33785437565713321,[9, 2, 7, 10, 1, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7302145723946007,[9, 2, 7, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22083919277174004,[5, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t10762 : CornerProof.Search := .done
def c10765 : Cut := ⟨10765,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f10765 : AnnotatedLeaf := [⟨⟨10282233150801980,[5, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨15914469642977206,[9, 2, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨36018484532432339,[9, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9842406711716409,[9, 0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t10765 : CornerProof.Search := .done
def c10773 : Cut := ⟨10773,[(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f10773 : AnnotatedLeaf := [⟨⟨24132603599214625,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4831649894678695,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33306833726029820,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9786506818004795,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t10773 : CornerProof.Search := .done
def c10778 : Cut := ⟨10778,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f10778 : AnnotatedLeaf := [⟨⟨24132603599214625,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4831649894678695,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33306833726029820,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9786506818004795,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t10778 : CornerProof.Search := .done
def c10785 : Cut := ⟨10785,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f10785 : AnnotatedLeaf := [⟨⟨4412250486026357,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17985150548234771,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨15302681806420030,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34357511197246776,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10785 : CornerProof.Search := .done
def c10794 : Cut := ⟨10794,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f10794 : AnnotatedLeaf := [⟨⟨41197228543735626,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27035278474911828,[2, 7, 10, 1, 3, 4, 12, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨3074335520245938,[0, 2, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨750751499034542,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t10794 : CornerProof.Search := .done
def c10804 : Cut := ⟨10804,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f10804 : AnnotatedLeaf := [⟨⟨1165208476146609,[0, 9, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨43209020321142204,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨11352368549239645,[0, 9, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16330996691399476,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t10804 : CornerProof.Search := .done
def c10836 : Cut := ⟨10836,[(63668139768255964,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f10836 : AnnotatedLeaf := [⟨⟨3369520895374191,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20997104872573352,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15166350135536963,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32524618134443428,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t10836 : CornerProof.Search := .done
def c10854 : Cut := ⟨10854,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(212227132560853208,219301370312881648),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f10854 : AnnotatedLeaf := [⟨⟨320810352604832,[0, 6, 2, 9, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨27145791405447948,[0, 6, 7, 8, 3, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13448660664411227,[0, 6, 2, 8, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨31142331615463928,[0, 6, 7, 3, 1, 5]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t10854 : CornerProof.Search := .done
def c10878 : Cut := ⟨10878,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-4457707586879620),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f10878 : AnnotatedLeaf := [⟨⟨20645896087174898,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19845280444835733,[4, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8846651908805538,[6, 2, 10, 1, 8, 4, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22719765597111765,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t10878 : CornerProof.Search := .done
def c10885 : Cut := ⟨10885,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4457714072063083),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f10885 : AnnotatedLeaf := [⟨⟨4527395062534452,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22712385025984836,[4, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25184214432447154,[4, 0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19633599516961491,[4, 9, 6, 2, 1, 11, 8]⟩,(.rotate 3 .terminal)⟩]
def t10885 : CornerProof.Search := .done
def c10889 : Cut := ⟨10889,[(66026219018932111,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-19037877553598949,-16318180760227671),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f10889 : AnnotatedLeaf := [⟨⟨20023241156888798,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨559448530811821,[2, 10, 1, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨41410453954080476,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10064450396146840,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t10889 : CornerProof.Search := .done
def cuts : List Cut := [c10730,c10733,c10734,c10755,c10756,c10758,c10762,c10765,c10773,c10778,c10785,c10794,c10804,c10836,c10854,c10878,c10885,c10889]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10730,t10730,c10730.box),(f10733,t10733,c10733.box),(f10734,t10734,c10734.box),(f10755,t10755,c10755.box),(f10756,t10756,c10756.box),(f10758,t10758,c10758.box),(f10762,t10762,c10762.box),(f10765,t10765,c10765.box),(f10773,t10773,c10773.box),(f10778,t10778,c10778.box),(f10785,t10785,c10785.box),(f10794,t10794,c10794.box),(f10804,t10804,c10804.box),(f10836,t10836,c10836.box),(f10854,t10854,c10854.box),(f10878,t10878,c10878.box),(f10885,t10885,c10885.box),(f10889,t10889,c10889.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10730 : FifthStrict.CornerKernel.rawCheck f10730 t10730 c10730.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10730 : StrictCut c10730 := physical c10730 f10730 t10730 check10730
theorem check10733 : FifthStrict.CornerKernel.rawCheck f10733 t10733 c10733.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10733 : StrictCut c10733 := physical c10733 f10733 t10733 check10733
theorem check10734 : FifthStrict.CornerKernel.rawCheck f10734 t10734 c10734.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10734 : StrictCut c10734 := physical c10734 f10734 t10734 check10734
theorem check10755 : FifthStrict.CornerKernel.rawCheck f10755 t10755 c10755.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10755 : StrictCut c10755 := physical c10755 f10755 t10755 check10755
theorem check10756 : FifthStrict.CornerKernel.rawCheck f10756 t10756 c10756.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10756 : StrictCut c10756 := physical c10756 f10756 t10756 check10756
theorem check10758 : FifthStrict.CornerKernel.rawCheck f10758 t10758 c10758.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10758 : StrictCut c10758 := physical c10758 f10758 t10758 check10758
theorem check10762 : FifthStrict.CornerKernel.rawCheck f10762 t10762 c10762.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10762 : StrictCut c10762 := physical c10762 f10762 t10762 check10762
theorem check10765 : FifthStrict.CornerKernel.rawCheck f10765 t10765 c10765.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10765 : StrictCut c10765 := physical c10765 f10765 t10765 check10765
theorem check10773 : FifthStrict.CornerKernel.rawCheck f10773 t10773 c10773.box = true := check_of_batch batchCheckOK 8 rfl
theorem area10773 : StrictCut c10773 := physical c10773 f10773 t10773 check10773
theorem check10778 : FifthStrict.CornerKernel.rawCheck f10778 t10778 c10778.box = true := check_of_batch batchCheckOK 9 rfl
theorem area10778 : StrictCut c10778 := physical c10778 f10778 t10778 check10778
theorem check10785 : FifthStrict.CornerKernel.rawCheck f10785 t10785 c10785.box = true := check_of_batch batchCheckOK 10 rfl
theorem area10785 : StrictCut c10785 := physical c10785 f10785 t10785 check10785
theorem check10794 : FifthStrict.CornerKernel.rawCheck f10794 t10794 c10794.box = true := check_of_batch batchCheckOK 11 rfl
theorem area10794 : StrictCut c10794 := physical c10794 f10794 t10794 check10794
theorem check10804 : FifthStrict.CornerKernel.rawCheck f10804 t10804 c10804.box = true := check_of_batch batchCheckOK 12 rfl
theorem area10804 : StrictCut c10804 := physical c10804 f10804 t10804 check10804
theorem check10836 : FifthStrict.CornerKernel.rawCheck f10836 t10836 c10836.box = true := check_of_batch batchCheckOK 13 rfl
theorem area10836 : StrictCut c10836 := physical c10836 f10836 t10836 check10836
theorem check10854 : FifthStrict.CornerKernel.rawCheck f10854 t10854 c10854.box = true := check_of_batch batchCheckOK 14 rfl
theorem area10854 : StrictCut c10854 := physical c10854 f10854 t10854 check10854
theorem check10878 : FifthStrict.CornerKernel.rawCheck f10878 t10878 c10878.box = true := check_of_batch batchCheckOK 15 rfl
theorem area10878 : StrictCut c10878 := physical c10878 f10878 t10878 check10878
theorem check10885 : FifthStrict.CornerKernel.rawCheck f10885 t10885 c10885.box = true := check_of_batch batchCheckOK 16 rfl
theorem area10885 : StrictCut c10885 := physical c10885 f10885 t10885 check10885
theorem check10889 : FifthStrict.CornerKernel.rawCheck f10889 t10889 c10889.box = true := check_of_batch batchCheckOK 17 rfl
theorem area10889 : StrictCut c10889 := physical c10889 f10889 t10889 check10889
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10730
  · exact area10733
  · exact area10734
  · exact area10755
  · exact area10756
  · exact area10758
  · exact area10762
  · exact area10765
  · exact area10773
  · exact area10778
  · exact area10785
  · exact area10794
  · exact area10804
  · exact area10836
  · exact area10854
  · exact area10878
  · exact area10885
  · exact area10889
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0463
