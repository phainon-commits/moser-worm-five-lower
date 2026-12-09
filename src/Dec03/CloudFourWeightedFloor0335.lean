import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0335
def c28065 : Cut := ⟨28065,[(0,4716158501352293),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f28065 : AnnotatedLeaf := [⟨⟨2519576785884481,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30334335834343399,[0, 9, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39203681417700054,[5, 12, 2, 7, 1, 11, 8]⟩,(.rotate 3 .terminal)⟩]
def t28065 : CornerProof.Search := .done
def c28069 : Cut := ⟨28069,[(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,16480220274820461),(-5439393586742557,0),(0,8610882487532388)]⟩
def f28069 : AnnotatedLeaf := [⟨⟨327843462013310,[5, 9, 1, 8]⟩,.terminal⟩,⟨⟨39708481829481481,[5, 0, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32021268746433144,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t28069 : CornerProof.Search := .done
def c28081 : Cut := ⟨28081,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f28081 : AnnotatedLeaf := [⟨⟨29287916217070227,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1892134851561525,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨40877542969296182,[0, 6, 2, 10, 1, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t28081 : CornerProof.Search := .done
def c28094 : Cut := ⟨28094,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]⟩
def f28094 : AnnotatedLeaf := [⟨⟨21510724650972588,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨25313096166053330,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25233773220902017,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t28094 : CornerProof.Search := .done
def c28097 : Cut := ⟨28097,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f28097 : AnnotatedLeaf := [⟨⟨15761704893400289,[0, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15986146500602707,[0, 9, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨40309742643924938,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t28097 : CornerProof.Search := .done
def c28145 : Cut := ⟨28145,[(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28145 : AnnotatedLeaf := [⟨⟨7383038011277657,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨32337278013325139,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨32337278013325139,[0, 2, 7, 1, 5]⟩,.terminal⟩]
def t28145 : CornerProof.Search := .done
def c28146 : Cut := ⟨28146,[(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4235077723764098,0)]⟩
def f28146 : AnnotatedLeaf := [⟨⟨32147048807648455,[0, 6, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨10957920318854407,[0, 2, 7, 10, 11, 4]⟩,.terminal⟩,⟨⟨28952624911425073,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t28146 : CornerProof.Search := .done
def c28148 : Cut := ⟨28148,[(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f28148 : AnnotatedLeaf := [⟨⟨32147048807648455,[0, 6, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨10957920318854407,[0, 2, 7, 10, 11, 4]⟩,.terminal⟩,⟨⟨28952624911425073,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t28148 : CornerProof.Search := .done
def c28149 : Cut := ⟨28149,[(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]⟩
def f28149 : AnnotatedLeaf := [⟨⟨25173211237837562,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22743333474393750,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24141049325696622,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28149 : CornerProof.Search := .done
def c28170 : Cut := ⟨28170,[(64847179393594037,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f28170 : AnnotatedLeaf := [⟨⟨10760459607636040,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1336676080902801,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨59960458349389094,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28170 : CornerProof.Search := .done
def c28190 : Cut := ⟨28190,[(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f28190 : AnnotatedLeaf := [⟨⟨44987377645913283,[0, 9, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4199856836489487,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22870359555525165,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t28190 : CornerProof.Search := .done
def c28191 : Cut := ⟨28191,[(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f28191 : AnnotatedLeaf := [⟨⟨44987377645913283,[0, 9, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4199856836489487,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22870359555525165,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t28191 : CornerProof.Search := .done
def c28192 : Cut := ⟨28192,[(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f28192 : AnnotatedLeaf := [⟨⟨44987377645913283,[0, 9, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4199856836489487,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22870359555525165,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t28192 : CornerProof.Search := .done
def c28193 : Cut := ⟨28193,[(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f28193 : AnnotatedLeaf := [⟨⟨44987377645913283,[0, 9, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4199856836489487,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22870359555525165,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t28193 : CornerProof.Search := .done
def c28205 : Cut := ⟨28205,[(61310060517579817,63668139768255964),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f28205 : AnnotatedLeaf := [⟨⟨12412501285183438,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19181876728948402,[2, 7, 1, 4, 0, 9, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨40463216023796094,[2, 7, 3, 11, 5, 0, 9, 6]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩]
def t28205 : CornerProof.Search := .done
def c28210 : Cut := ⟨28210,[(61310060517579817,63668139768255964),(328952055469322472,339563412097365133),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]⟩
def f28210 : AnnotatedLeaf := [⟨⟨42267191653536081,[0, 6, 2, 7, 10, 11, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18315348059787706,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨11475054324604147,[0, 9, 2, 7, 10, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28210 : CornerProof.Search := .done
def c28216 : Cut := ⟨28216,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-2152720621883098),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f28216 : AnnotatedLeaf := [⟨⟨23428950384795153,[2, 10, 1, 11, 5, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨37080490574314453,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨11548153078818329,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t28216 : CornerProof.Search := .done
def c28222 : Cut := ⟨28222,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,14148475504056880),(111691432486609,5439393586742556),(-7508178640786514,-4305441243766195),(0,5327083179523162),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f28222 : AnnotatedLeaf := [⟨⟨21996041604564157,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨26615949538586460,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨23445602894777318,[0, 6, 7, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t28222 : CornerProof.Search := .done
def cuts : List Cut := [c28065,c28069,c28081,c28094,c28097,c28145,c28146,c28148,c28149,c28170,c28190,c28191,c28192,c28193,c28205,c28210,c28216,c28222]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28065,t28065,c28065.box),(f28069,t28069,c28069.box),(f28081,t28081,c28081.box),(f28094,t28094,c28094.box),(f28097,t28097,c28097.box),(f28145,t28145,c28145.box),(f28146,t28146,c28146.box),(f28148,t28148,c28148.box),(f28149,t28149,c28149.box),(f28170,t28170,c28170.box),(f28190,t28190,c28190.box),(f28191,t28191,c28191.box),(f28192,t28192,c28192.box),(f28193,t28193,c28193.box),(f28205,t28205,c28205.box),(f28210,t28210,c28210.box),(f28216,t28216,c28216.box),(f28222,t28222,c28222.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28065 : FifthStrict.CornerKernel.rawCheck f28065 t28065 c28065.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28065 : StrictCut c28065 := physical c28065 f28065 t28065 check28065
theorem check28069 : FifthStrict.CornerKernel.rawCheck f28069 t28069 c28069.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28069 : StrictCut c28069 := physical c28069 f28069 t28069 check28069
theorem check28081 : FifthStrict.CornerKernel.rawCheck f28081 t28081 c28081.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28081 : StrictCut c28081 := physical c28081 f28081 t28081 check28081
theorem check28094 : FifthStrict.CornerKernel.rawCheck f28094 t28094 c28094.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28094 : StrictCut c28094 := physical c28094 f28094 t28094 check28094
theorem check28097 : FifthStrict.CornerKernel.rawCheck f28097 t28097 c28097.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28097 : StrictCut c28097 := physical c28097 f28097 t28097 check28097
theorem check28145 : FifthStrict.CornerKernel.rawCheck f28145 t28145 c28145.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28145 : StrictCut c28145 := physical c28145 f28145 t28145 check28145
theorem check28146 : FifthStrict.CornerKernel.rawCheck f28146 t28146 c28146.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28146 : StrictCut c28146 := physical c28146 f28146 t28146 check28146
theorem check28148 : FifthStrict.CornerKernel.rawCheck f28148 t28148 c28148.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28148 : StrictCut c28148 := physical c28148 f28148 t28148 check28148
theorem check28149 : FifthStrict.CornerKernel.rawCheck f28149 t28149 c28149.box = true := check_of_batch batchCheckOK 8 rfl
theorem area28149 : StrictCut c28149 := physical c28149 f28149 t28149 check28149
theorem check28170 : FifthStrict.CornerKernel.rawCheck f28170 t28170 c28170.box = true := check_of_batch batchCheckOK 9 rfl
theorem area28170 : StrictCut c28170 := physical c28170 f28170 t28170 check28170
theorem check28190 : FifthStrict.CornerKernel.rawCheck f28190 t28190 c28190.box = true := check_of_batch batchCheckOK 10 rfl
theorem area28190 : StrictCut c28190 := physical c28190 f28190 t28190 check28190
theorem check28191 : FifthStrict.CornerKernel.rawCheck f28191 t28191 c28191.box = true := check_of_batch batchCheckOK 11 rfl
theorem area28191 : StrictCut c28191 := physical c28191 f28191 t28191 check28191
theorem check28192 : FifthStrict.CornerKernel.rawCheck f28192 t28192 c28192.box = true := check_of_batch batchCheckOK 12 rfl
theorem area28192 : StrictCut c28192 := physical c28192 f28192 t28192 check28192
theorem check28193 : FifthStrict.CornerKernel.rawCheck f28193 t28193 c28193.box = true := check_of_batch batchCheckOK 13 rfl
theorem area28193 : StrictCut c28193 := physical c28193 f28193 t28193 check28193
theorem check28205 : FifthStrict.CornerKernel.rawCheck f28205 t28205 c28205.box = true := check_of_batch batchCheckOK 14 rfl
theorem area28205 : StrictCut c28205 := physical c28205 f28205 t28205 check28205
theorem check28210 : FifthStrict.CornerKernel.rawCheck f28210 t28210 c28210.box = true := check_of_batch batchCheckOK 15 rfl
theorem area28210 : StrictCut c28210 := physical c28210 f28210 t28210 check28210
theorem check28216 : FifthStrict.CornerKernel.rawCheck f28216 t28216 c28216.box = true := check_of_batch batchCheckOK 16 rfl
theorem area28216 : StrictCut c28216 := physical c28216 f28216 t28216 check28216
theorem check28222 : FifthStrict.CornerKernel.rawCheck f28222 t28222 c28222.box = true := check_of_batch batchCheckOK 17 rfl
theorem area28222 : StrictCut c28222 := physical c28222 f28222 t28222 check28222
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28065
  · exact area28069
  · exact area28081
  · exact area28094
  · exact area28097
  · exact area28145
  · exact area28146
  · exact area28148
  · exact area28149
  · exact area28170
  · exact area28190
  · exact area28191
  · exact area28192
  · exact area28193
  · exact area28205
  · exact area28210
  · exact area28216
  · exact area28222
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0335
