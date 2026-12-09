import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0433
def c6188 : Cut := ⟨6188,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-12579411965190788,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6188 : AnnotatedLeaf := [⟨⟨24738125611539109,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨11506846135093681,[2, 7, 10, 1, 0, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨256266852415585,[0, 9, 2, 7, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨35556355438879559,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t6188 : CornerProof.Search := .done
def c6191 : Cut := ⟨6191,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6191 : AnnotatedLeaf := [⟨⟨20726967870054188,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨24200650107280431,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨19177246596185901,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7952729464407413,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t6191 : CornerProof.Search := .done
def c6195 : Cut := ⟨6195,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6195 : AnnotatedLeaf := [⟨⟨27301983374226966,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨12039713267983257,[2, 7, 10, 1, 0, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19651731441406849,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13064165954310862,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.rotate 4 .terminal)⟩]
def t6195 : CornerProof.Search := .done
def c6199 : Cut := ⟨6199,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6199 : AnnotatedLeaf := [⟨⟨20726967870054188,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨24200650107280431,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨19177246596185901,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7952729464407413,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t6199 : CornerProof.Search := .done
def c6200 : Cut := ⟨6200,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6200 : AnnotatedLeaf := [⟨⟨8014760892753310,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25589818270605742,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15901421109475317,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22551593765093565,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6200 : CornerProof.Search := .done
def c6201 : Cut := ⟨6201,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6201 : AnnotatedLeaf := [⟨⟨10977378463318033,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17551978771633964,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17982142792202034,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25546094010773903,[0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6201 : CornerProof.Search := .done
def c6203 : Cut := ⟨6203,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-8513339563635127,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6203 : AnnotatedLeaf := [⟨⟨8014760892753310,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25589818270605742,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15901421109475317,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22551593765093565,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6203 : CornerProof.Search := .done
def c6254 : Cut := ⟨6254,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6254 : AnnotatedLeaf := [⟨⟨25890108493926018,[5, 9, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16419941503334348,[5, 9, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16392615462235315,[4, 6, 0, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13354928578432254,[4, 6, 0, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6254 : CornerProof.Search := .done
def c6289 : Cut := ⟨6289,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12692562563956665,-11118964501900751),(-19437171380305229,-16318180760227671),(-17221764975064777,-13278169586671322),(-5439393586742557,-2719696793371279),(-2152720621883098,-694240330910297)]⟩
def f6289 : AnnotatedLeaf := [⟨⟨8768456376849866,[8, 1, 11, 4, 0, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22719981769893879,[0, 7, 8, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21993011438619674,[9, 8, 2, 10, 1, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18576144452564516,[9, 8, 2, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t6289 : CornerProof.Search := .done
def c6296 : Cut := ⟨6296,[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-15040498737303555,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-518483932716447)]⟩
def f6296 : AnnotatedLeaf := [⟨⟨37910448895726541,[4, 0, 8, 2, 5, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2164783781536202,[4, 2, 5, 10, 1, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5915652772243441,[2, 5, 10, 1, 12, 0, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26066708588421749,[2, 5, 10, 1, 12, 0, 9, 8]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t6296 : CornerProof.Search := .done
def c6307 : Cut := ⟨6307,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f6307 : AnnotatedLeaf := [⟨⟨9966023243547115,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28007946582988159,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4933873098490035,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨29149751112902624,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6307 : CornerProof.Search := .done
def c6333 : Cut := ⟨6333,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f6333 : AnnotatedLeaf := [⟨⟨7906300811013737,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨10412306557867492,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8548390034699837,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨45190596634346868,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t6333 : CornerProof.Search := .done
def c6334 : Cut := ⟨6334,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f6334 : AnnotatedLeaf := [⟨⟨7906300811013737,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨10412306557867492,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8548390034699837,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨45190596634346868,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩]
def t6334 : CornerProof.Search := .done
def c6335 : Cut := ⟨6335,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f6335 : AnnotatedLeaf := [⟨⟨13533341235715125,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨4931229670586627,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨12584688598686996,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨41008334532939186,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6335 : CornerProof.Search := .done
def c6342 : Cut := ⟨6342,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f6342 : AnnotatedLeaf := [⟨⟨15838371219095289,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38951417004345306,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11141987695829404,[0, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨6125818118657936,[0, 6, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6342 : CornerProof.Search := .done
def c6344 : Cut := ⟨6344,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f6344 : AnnotatedLeaf := [⟨⟨7356311712916839,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9618743624602383,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨47594642831191994,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7487895869216717,[0, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩]
def t6344 : CornerProof.Search := .done
def c6353 : Cut := ⟨6353,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f6353 : AnnotatedLeaf := [⟨⟨18165651434592860,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2608124255914831,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1995606676188363,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨49288211671231880,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6353 : CornerProof.Search := .done
def c6355 : Cut := ⟨6355,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f6355 : AnnotatedLeaf := [⟨⟨18165651434592860,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2608124255914831,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1995606676188363,[0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨49288211671231880,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6355 : CornerProof.Search := .done
def cuts : List Cut := [c6188,c6191,c6195,c6199,c6200,c6201,c6203,c6254,c6289,c6296,c6307,c6333,c6334,c6335,c6342,c6344,c6353,c6355]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6188,t6188,c6188.box),(f6191,t6191,c6191.box),(f6195,t6195,c6195.box),(f6199,t6199,c6199.box),(f6200,t6200,c6200.box),(f6201,t6201,c6201.box),(f6203,t6203,c6203.box),(f6254,t6254,c6254.box),(f6289,t6289,c6289.box),(f6296,t6296,c6296.box),(f6307,t6307,c6307.box),(f6333,t6333,c6333.box),(f6334,t6334,c6334.box),(f6335,t6335,c6335.box),(f6342,t6342,c6342.box),(f6344,t6344,c6344.box),(f6353,t6353,c6353.box),(f6355,t6355,c6355.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6188 : FifthStrict.CornerKernel.rawCheck f6188 t6188 c6188.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6188 : StrictCut c6188 := physical c6188 f6188 t6188 check6188
theorem check6191 : FifthStrict.CornerKernel.rawCheck f6191 t6191 c6191.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6191 : StrictCut c6191 := physical c6191 f6191 t6191 check6191
theorem check6195 : FifthStrict.CornerKernel.rawCheck f6195 t6195 c6195.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6195 : StrictCut c6195 := physical c6195 f6195 t6195 check6195
theorem check6199 : FifthStrict.CornerKernel.rawCheck f6199 t6199 c6199.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6199 : StrictCut c6199 := physical c6199 f6199 t6199 check6199
theorem check6200 : FifthStrict.CornerKernel.rawCheck f6200 t6200 c6200.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6200 : StrictCut c6200 := physical c6200 f6200 t6200 check6200
theorem check6201 : FifthStrict.CornerKernel.rawCheck f6201 t6201 c6201.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6201 : StrictCut c6201 := physical c6201 f6201 t6201 check6201
theorem check6203 : FifthStrict.CornerKernel.rawCheck f6203 t6203 c6203.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6203 : StrictCut c6203 := physical c6203 f6203 t6203 check6203
theorem check6254 : FifthStrict.CornerKernel.rawCheck f6254 t6254 c6254.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6254 : StrictCut c6254 := physical c6254 f6254 t6254 check6254
theorem check6289 : FifthStrict.CornerKernel.rawCheck f6289 t6289 c6289.box = true := check_of_batch batchCheckOK 8 rfl
theorem area6289 : StrictCut c6289 := physical c6289 f6289 t6289 check6289
theorem check6296 : FifthStrict.CornerKernel.rawCheck f6296 t6296 c6296.box = true := check_of_batch batchCheckOK 9 rfl
theorem area6296 : StrictCut c6296 := physical c6296 f6296 t6296 check6296
theorem check6307 : FifthStrict.CornerKernel.rawCheck f6307 t6307 c6307.box = true := check_of_batch batchCheckOK 10 rfl
theorem area6307 : StrictCut c6307 := physical c6307 f6307 t6307 check6307
theorem check6333 : FifthStrict.CornerKernel.rawCheck f6333 t6333 c6333.box = true := check_of_batch batchCheckOK 11 rfl
theorem area6333 : StrictCut c6333 := physical c6333 f6333 t6333 check6333
theorem check6334 : FifthStrict.CornerKernel.rawCheck f6334 t6334 c6334.box = true := check_of_batch batchCheckOK 12 rfl
theorem area6334 : StrictCut c6334 := physical c6334 f6334 t6334 check6334
theorem check6335 : FifthStrict.CornerKernel.rawCheck f6335 t6335 c6335.box = true := check_of_batch batchCheckOK 13 rfl
theorem area6335 : StrictCut c6335 := physical c6335 f6335 t6335 check6335
theorem check6342 : FifthStrict.CornerKernel.rawCheck f6342 t6342 c6342.box = true := check_of_batch batchCheckOK 14 rfl
theorem area6342 : StrictCut c6342 := physical c6342 f6342 t6342 check6342
theorem check6344 : FifthStrict.CornerKernel.rawCheck f6344 t6344 c6344.box = true := check_of_batch batchCheckOK 15 rfl
theorem area6344 : StrictCut c6344 := physical c6344 f6344 t6344 check6344
theorem check6353 : FifthStrict.CornerKernel.rawCheck f6353 t6353 c6353.box = true := check_of_batch batchCheckOK 16 rfl
theorem area6353 : StrictCut c6353 := physical c6353 f6353 t6353 check6353
theorem check6355 : FifthStrict.CornerKernel.rawCheck f6355 t6355 c6355.box = true := check_of_batch batchCheckOK 17 rfl
theorem area6355 : StrictCut c6355 := physical c6355 f6355 t6355 check6355
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6188
  · exact area6191
  · exact area6195
  · exact area6199
  · exact area6200
  · exact area6201
  · exact area6203
  · exact area6254
  · exact area6289
  · exact area6296
  · exact area6307
  · exact area6333
  · exact area6334
  · exact area6335
  · exact area6342
  · exact area6344
  · exact area6353
  · exact area6355
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0433
