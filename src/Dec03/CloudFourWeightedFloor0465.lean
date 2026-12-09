import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0465
def c11104 : Cut := ⟨11104,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16496585995578355,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11104 : AnnotatedLeaf := [⟨⟨14955172674072264,[8, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨40358145459222471,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10415940350277231,[8, 5, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6328335554355968,[0, 8, 5, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t11104 : CornerProof.Search := .done
def c11143 : Cut := ⟨11143,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f11143 : AnnotatedLeaf := [⟨⟨12031956988561014,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6449007092441960,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨42608678716577315,[9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10967951240347645,[9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t11143 : CornerProof.Search := .done
def c11176 : Cut := ⟨11176,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]⟩
def f11176 : AnnotatedLeaf := [⟨⟨27775342579996105,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1726544555072918,[9, 2, 1, 11, 6, 4, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨12647693872768621,[9, 2, 1, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨29908013030090290,[9, 8, 5, 1, 11, 4, 7, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t11176 : CornerProof.Search := .done
def c11177 : Cut := ⟨11177,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f11177 : AnnotatedLeaf := [⟨⟨20212254206830588,[2, 10, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16123512197960218,[2, 10, 1, 4, 7, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1344985833368173,[4, 7, 0, 9, 2, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34376841799768955,[4, 7, 0, 9, 2, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t11177 : CornerProof.Search := .done
def c11178 : Cut := ⟨11178,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]⟩
def f11178 : AnnotatedLeaf := [⟨⟨27775342579996105,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1726544555072918,[9, 2, 1, 11, 6, 4, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨12647693872768621,[9, 2, 1, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨29908013030090290,[9, 8, 5, 1, 11, 4, 7, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t11178 : CornerProof.Search := .done
def c11183 : Cut := ⟨11183,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f11183 : AnnotatedLeaf := [⟨⟨23674282641430671,[0, 2, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9528994882421828,[0, 2, 8, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨18377135645235378,[4, 0, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20477180868840057,[2, 5, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩]
def t11183 : CornerProof.Search := .done
def c11190 : Cut := ⟨11190,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f11190 : AnnotatedLeaf := [⟨⟨7725194280577759,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8929891616459054,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21772841837937388,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33629666302953733,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t11190 : CornerProof.Search := .done
def c11195 : Cut := ⟨11195,[(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(0,16318180760227669),(0,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f11195 : AnnotatedLeaf := [⟨⟨39599034670360,[0, 9, 2, 3, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11498330452186203,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨322393818556209,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨60197270732515162,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11195 : CornerProof.Search := .done
def c11197 : Cut := ⟨11197,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f11197 : AnnotatedLeaf := [⟨⟨1148579962508467,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37008407543945829,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨1821374656396385,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32079231875077253,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t11197 : CornerProof.Search := .done
def c11199 : Cut := ⟨11199,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f11199 : AnnotatedLeaf := [⟨⟨4089098329583788,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨7523995851614595,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29673963047360122,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30770536809369429,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t11199 : CornerProof.Search := .done
def c11203 : Cut := ⟨11203,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f11203 : AnnotatedLeaf := [⟨⟨16858753804281255,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6604709285754303,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15176943466551666,[0, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33417187481340710,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t11203 : CornerProof.Search := .done
def c11206 : Cut := ⟨11206,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f11206 : AnnotatedLeaf := [⟨⟨19444820365969948,[5, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨31052758405582448,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16593341402030376,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨4966673864345161,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t11206 : CornerProof.Search := .done
def c11228 : Cut := ⟨11228,[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f11228 : AnnotatedLeaf := [⟨⟨29120980159141080,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13315115834292692,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10244512822289722,[2, 7, 10, 1, 11, 3, 5, 4, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19376985222204440,[0, 9, 2, 7, 1, 11, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t11228 : CornerProof.Search := .done
def c11230 : Cut := ⟨11230,[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f11230 : AnnotatedLeaf := [⟨⟨15844799981462571,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27113944110611005,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25156452442904191,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨3942397502950167,[0, 9, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t11230 : CornerProof.Search := .done
def c11249 : Cut := ⟨11249,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f11249 : AnnotatedLeaf := [⟨⟨13577147051166267,[5, 6, 0, 9, 10, 1, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26237196567514623,[4, 0, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21402262652822583,[5, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨10840987766424461,[5, 0, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t11249 : CornerProof.Search := .done
def c11260 : Cut := ⟨11260,[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f11260 : AnnotatedLeaf := [⟨⟨19262318099199773,[9, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21137999179391306,[4, 0, 9, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2400225201206301,[5, 0, 2, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨29257051558130553,[5, 0, 2, 7, 10, 1, 8]⟩,(.rotate 6 .terminal)⟩]
def t11260 : CornerProof.Search := .done
def c11263 : Cut := ⟨11263,[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f11263 : AnnotatedLeaf := [⟨⟨6125637398212089,[4, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨39829584560210196,[5, 9, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11115472590893673,[9, 7, 1, 11, 4, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14986899488611976,[5, 0, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t11263 : CornerProof.Search := .done
def c11287 : Cut := ⟨11287,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]⟩
def f11287 : AnnotatedLeaf := [⟨⟨22268368221193351,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14985084501933348,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13931475223387771,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20872666091413463,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11287 : CornerProof.Search := .done
def cuts : List Cut := [c11104,c11143,c11176,c11177,c11178,c11183,c11190,c11195,c11197,c11199,c11203,c11206,c11228,c11230,c11249,c11260,c11263,c11287]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11104,t11104,c11104.box),(f11143,t11143,c11143.box),(f11176,t11176,c11176.box),(f11177,t11177,c11177.box),(f11178,t11178,c11178.box),(f11183,t11183,c11183.box),(f11190,t11190,c11190.box),(f11195,t11195,c11195.box),(f11197,t11197,c11197.box),(f11199,t11199,c11199.box),(f11203,t11203,c11203.box),(f11206,t11206,c11206.box),(f11228,t11228,c11228.box),(f11230,t11230,c11230.box),(f11249,t11249,c11249.box),(f11260,t11260,c11260.box),(f11263,t11263,c11263.box),(f11287,t11287,c11287.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11104 : FifthStrict.CornerKernel.rawCheck f11104 t11104 c11104.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11104 : StrictCut c11104 := physical c11104 f11104 t11104 check11104
theorem check11143 : FifthStrict.CornerKernel.rawCheck f11143 t11143 c11143.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11143 : StrictCut c11143 := physical c11143 f11143 t11143 check11143
theorem check11176 : FifthStrict.CornerKernel.rawCheck f11176 t11176 c11176.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11176 : StrictCut c11176 := physical c11176 f11176 t11176 check11176
theorem check11177 : FifthStrict.CornerKernel.rawCheck f11177 t11177 c11177.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11177 : StrictCut c11177 := physical c11177 f11177 t11177 check11177
theorem check11178 : FifthStrict.CornerKernel.rawCheck f11178 t11178 c11178.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11178 : StrictCut c11178 := physical c11178 f11178 t11178 check11178
theorem check11183 : FifthStrict.CornerKernel.rawCheck f11183 t11183 c11183.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11183 : StrictCut c11183 := physical c11183 f11183 t11183 check11183
theorem check11190 : FifthStrict.CornerKernel.rawCheck f11190 t11190 c11190.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11190 : StrictCut c11190 := physical c11190 f11190 t11190 check11190
theorem check11195 : FifthStrict.CornerKernel.rawCheck f11195 t11195 c11195.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11195 : StrictCut c11195 := physical c11195 f11195 t11195 check11195
theorem check11197 : FifthStrict.CornerKernel.rawCheck f11197 t11197 c11197.box = true := check_of_batch batchCheckOK 8 rfl
theorem area11197 : StrictCut c11197 := physical c11197 f11197 t11197 check11197
theorem check11199 : FifthStrict.CornerKernel.rawCheck f11199 t11199 c11199.box = true := check_of_batch batchCheckOK 9 rfl
theorem area11199 : StrictCut c11199 := physical c11199 f11199 t11199 check11199
theorem check11203 : FifthStrict.CornerKernel.rawCheck f11203 t11203 c11203.box = true := check_of_batch batchCheckOK 10 rfl
theorem area11203 : StrictCut c11203 := physical c11203 f11203 t11203 check11203
theorem check11206 : FifthStrict.CornerKernel.rawCheck f11206 t11206 c11206.box = true := check_of_batch batchCheckOK 11 rfl
theorem area11206 : StrictCut c11206 := physical c11206 f11206 t11206 check11206
theorem check11228 : FifthStrict.CornerKernel.rawCheck f11228 t11228 c11228.box = true := check_of_batch batchCheckOK 12 rfl
theorem area11228 : StrictCut c11228 := physical c11228 f11228 t11228 check11228
theorem check11230 : FifthStrict.CornerKernel.rawCheck f11230 t11230 c11230.box = true := check_of_batch batchCheckOK 13 rfl
theorem area11230 : StrictCut c11230 := physical c11230 f11230 t11230 check11230
theorem check11249 : FifthStrict.CornerKernel.rawCheck f11249 t11249 c11249.box = true := check_of_batch batchCheckOK 14 rfl
theorem area11249 : StrictCut c11249 := physical c11249 f11249 t11249 check11249
theorem check11260 : FifthStrict.CornerKernel.rawCheck f11260 t11260 c11260.box = true := check_of_batch batchCheckOK 15 rfl
theorem area11260 : StrictCut c11260 := physical c11260 f11260 t11260 check11260
theorem check11263 : FifthStrict.CornerKernel.rawCheck f11263 t11263 c11263.box = true := check_of_batch batchCheckOK 16 rfl
theorem area11263 : StrictCut c11263 := physical c11263 f11263 t11263 check11263
theorem check11287 : FifthStrict.CornerKernel.rawCheck f11287 t11287 c11287.box = true := check_of_batch batchCheckOK 17 rfl
theorem area11287 : StrictCut c11287 := physical c11287 f11287 t11287 check11287
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11104
  · exact area11143
  · exact area11176
  · exact area11177
  · exact area11178
  · exact area11183
  · exact area11190
  · exact area11195
  · exact area11197
  · exact area11199
  · exact area11203
  · exact area11206
  · exact area11228
  · exact area11230
  · exact area11249
  · exact area11260
  · exact area11263
  · exact area11287
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0465
