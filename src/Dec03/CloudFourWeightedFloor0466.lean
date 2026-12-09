import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0466
def c11288 : Cut := ⟨11288,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]⟩
def f11288 : AnnotatedLeaf := [⟨⟨998778205283920,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨15076296301503250,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6533683916750968,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨49448835614389795,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11288 : CornerProof.Search := .done
def c11312 : Cut := ⟨11312,[(60131020892241743,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(0,339962099171409),(-3229080932824647,-3094535893956954),(-5439393586742557,-4079545190056918),(-4305441243766195,-3560045785696490),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f11312 : AnnotatedLeaf := [⟨⟨30617833395661105,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9125072219989739,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16569656431158079,[2, 7, 10, 1, 11, 4, 5, 12, 0, 6]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15745031991119011,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11312 : CornerProof.Search := .done
def c11313 : Cut := ⟨11313,[(60131020892241743,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(0,339962099171409),(-3094535893956954,-2959990855089260),(-5439393586742557,-4079545190056918),(-4305441243766195,-3374929826613054),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f11313 : AnnotatedLeaf := [⟨⟨30617833395661105,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9125072219989739,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16569656431158079,[2, 7, 10, 1, 11, 4, 5, 12, 0, 6]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15745031991119011,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11313 : CornerProof.Search := .done
def c11317 : Cut := ⟨11317,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f11317 : AnnotatedLeaf := [⟨⟨6965203124490109,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16302453325637763,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25844085020383617,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨22945852567416445,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11317 : CornerProof.Search := .done
def c11327 : Cut := ⟨11327,[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f11327 : AnnotatedLeaf := [⟨⟨10207605715220122,[0, 9, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨40635272809574528,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13877644323409005,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7337071189724279,[2, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t11327 : CornerProof.Search := .done
def c11328 : Cut := ⟨11328,[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f11328 : AnnotatedLeaf := [⟨⟨10207605715220122,[0, 9, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨40635272809574528,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13877644323409005,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7337071189724279,[2, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t11328 : CornerProof.Search := .done
def c11334 : Cut := ⟨11334,[(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f11334 : AnnotatedLeaf := [⟨⟨44176862515132405,[2, 7, 10, 3, 5, 12, 0]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12602415271223484,[0, 9, 6, 2, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨1613872276342809,[2, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13664443975229235,[2, 7, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t11334 : CornerProof.Search := .done
def c11368 : Cut := ⟨11368,[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f11368 : AnnotatedLeaf := [⟨⟨13521618329856282,[0, 9, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24388775191490892,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29094255625716095,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5052944890864665,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t11368 : CornerProof.Search := .done
def c11381 : Cut := ⟨11381,[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f11381 : AnnotatedLeaf := [⟨⟨5785483406446040,[0, 9, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨8826418649629265,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25863391797705561,[2, 7, 10, 1, 3, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨31582300184147068,[0, 2, 7, 1, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t11381 : CornerProof.Search := .done
def c11399 : Cut := ⟨11399,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-618026454848261),(0,5439393586742556),(-4305441243766195,0)]⟩
def f11399 : AnnotatedLeaf := [⟨⟨13782243297616876,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3467346068867299,[0, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨44871901244184643,[0, 2, 7, 1, 3, 8, 5]⟩,.terminal⟩,⟨⟨9936103427259116,[0, 9, 2, 7, 1, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t11399 : CornerProof.Search := .done
def c11404 : Cut := ⟨11404,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-289722688924237),(-2719696793371279,0),(2152720621883097,3229080932824645)]⟩
def f11404 : AnnotatedLeaf := [⟨⟨11682971672658816,[0, 2, 7, 12, 1, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6868899296111024,[0, 2, 7, 12, 1, 9, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3547551283573139,[0, 6, 2, 7, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨49958171785584956,[0, 6, 2, 7, 12, 1, 9, 8, 4, 10]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t11404 : CornerProof.Search := .done
def c11415 : Cut := ⟨11415,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f11415 : AnnotatedLeaf := [⟨⟨6802923513993984,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨47725862736354010,[0, 6, 2, 10, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12223147186649067,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5305660600930873,[0, 2, 10, 1, 8, 4, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t11415 : CornerProof.Search := .done
def c11419 : Cut := ⟨11419,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f11419 : AnnotatedLeaf := [⟨⟨6802923513993984,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨47725862736354010,[0, 6, 2, 10, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12223147186649067,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5305660600930873,[0, 2, 10, 1, 8, 4, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t11419 : CornerProof.Search := .done
def c11434 : Cut := ⟨11434,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11434 : AnnotatedLeaf := [⟨⟨6902206628787262,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26755887547935937,[0, 2, 7, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27039310817874191,[0, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11360189043330543,[0, 2, 7, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t11434 : CornerProof.Search := .done
def c11441 : Cut := ⟨11441,[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11441 : AnnotatedLeaf := [⟨⟨18973761787287910,[2, 7, 10, 1, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23930831166981350,[0, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18277048583865419,[0, 2, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10875952499793255,[0, 2, 7, 1, 11]⟩,.terminal⟩]
def t11441 : CornerProof.Search := .done
def c11454 : Cut := ⟨11454,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f11454 : AnnotatedLeaf := [⟨⟨7158112177268230,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨28490784920487898,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19542560924305096,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16866136015866711,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t11454 : CornerProof.Search := .done
def c11460 : Cut := ⟨11460,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9271088575626691),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f11460 : AnnotatedLeaf := [⟨⟨10473097586789620,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12562460055905394,[2, 10, 1, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨8843197179516984,[6, 2, 7, 10, 1, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40178839215715936,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t11460 : CornerProof.Search := .done
def c11464 : Cut := ⟨11464,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f11464 : AnnotatedLeaf := [⟨⟨7158112177268230,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28490784920487898,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19542560924305096,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16866136015866711,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t11464 : CornerProof.Search := .done
def cuts : List Cut := [c11288,c11312,c11313,c11317,c11327,c11328,c11334,c11368,c11381,c11399,c11404,c11415,c11419,c11434,c11441,c11454,c11460,c11464]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11288,t11288,c11288.box),(f11312,t11312,c11312.box),(f11313,t11313,c11313.box),(f11317,t11317,c11317.box),(f11327,t11327,c11327.box),(f11328,t11328,c11328.box),(f11334,t11334,c11334.box),(f11368,t11368,c11368.box),(f11381,t11381,c11381.box),(f11399,t11399,c11399.box),(f11404,t11404,c11404.box),(f11415,t11415,c11415.box),(f11419,t11419,c11419.box),(f11434,t11434,c11434.box),(f11441,t11441,c11441.box),(f11454,t11454,c11454.box),(f11460,t11460,c11460.box),(f11464,t11464,c11464.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11288 : FifthStrict.CornerKernel.rawCheck f11288 t11288 c11288.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11288 : StrictCut c11288 := physical c11288 f11288 t11288 check11288
theorem check11312 : FifthStrict.CornerKernel.rawCheck f11312 t11312 c11312.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11312 : StrictCut c11312 := physical c11312 f11312 t11312 check11312
theorem check11313 : FifthStrict.CornerKernel.rawCheck f11313 t11313 c11313.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11313 : StrictCut c11313 := physical c11313 f11313 t11313 check11313
theorem check11317 : FifthStrict.CornerKernel.rawCheck f11317 t11317 c11317.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11317 : StrictCut c11317 := physical c11317 f11317 t11317 check11317
theorem check11327 : FifthStrict.CornerKernel.rawCheck f11327 t11327 c11327.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11327 : StrictCut c11327 := physical c11327 f11327 t11327 check11327
theorem check11328 : FifthStrict.CornerKernel.rawCheck f11328 t11328 c11328.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11328 : StrictCut c11328 := physical c11328 f11328 t11328 check11328
theorem check11334 : FifthStrict.CornerKernel.rawCheck f11334 t11334 c11334.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11334 : StrictCut c11334 := physical c11334 f11334 t11334 check11334
theorem check11368 : FifthStrict.CornerKernel.rawCheck f11368 t11368 c11368.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11368 : StrictCut c11368 := physical c11368 f11368 t11368 check11368
theorem check11381 : FifthStrict.CornerKernel.rawCheck f11381 t11381 c11381.box = true := check_of_batch batchCheckOK 8 rfl
theorem area11381 : StrictCut c11381 := physical c11381 f11381 t11381 check11381
theorem check11399 : FifthStrict.CornerKernel.rawCheck f11399 t11399 c11399.box = true := check_of_batch batchCheckOK 9 rfl
theorem area11399 : StrictCut c11399 := physical c11399 f11399 t11399 check11399
theorem check11404 : FifthStrict.CornerKernel.rawCheck f11404 t11404 c11404.box = true := check_of_batch batchCheckOK 10 rfl
theorem area11404 : StrictCut c11404 := physical c11404 f11404 t11404 check11404
theorem check11415 : FifthStrict.CornerKernel.rawCheck f11415 t11415 c11415.box = true := check_of_batch batchCheckOK 11 rfl
theorem area11415 : StrictCut c11415 := physical c11415 f11415 t11415 check11415
theorem check11419 : FifthStrict.CornerKernel.rawCheck f11419 t11419 c11419.box = true := check_of_batch batchCheckOK 12 rfl
theorem area11419 : StrictCut c11419 := physical c11419 f11419 t11419 check11419
theorem check11434 : FifthStrict.CornerKernel.rawCheck f11434 t11434 c11434.box = true := check_of_batch batchCheckOK 13 rfl
theorem area11434 : StrictCut c11434 := physical c11434 f11434 t11434 check11434
theorem check11441 : FifthStrict.CornerKernel.rawCheck f11441 t11441 c11441.box = true := check_of_batch batchCheckOK 14 rfl
theorem area11441 : StrictCut c11441 := physical c11441 f11441 t11441 check11441
theorem check11454 : FifthStrict.CornerKernel.rawCheck f11454 t11454 c11454.box = true := check_of_batch batchCheckOK 15 rfl
theorem area11454 : StrictCut c11454 := physical c11454 f11454 t11454 check11454
theorem check11460 : FifthStrict.CornerKernel.rawCheck f11460 t11460 c11460.box = true := check_of_batch batchCheckOK 16 rfl
theorem area11460 : StrictCut c11460 := physical c11460 f11460 t11460 check11460
theorem check11464 : FifthStrict.CornerKernel.rawCheck f11464 t11464 c11464.box = true := check_of_batch batchCheckOK 17 rfl
theorem area11464 : StrictCut c11464 := physical c11464 f11464 t11464 check11464
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11288
  · exact area11312
  · exact area11313
  · exact area11317
  · exact area11327
  · exact area11328
  · exact area11334
  · exact area11368
  · exact area11381
  · exact area11399
  · exact area11404
  · exact area11415
  · exact area11419
  · exact area11434
  · exact area11441
  · exact area11454
  · exact area11460
  · exact area11464
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0466
