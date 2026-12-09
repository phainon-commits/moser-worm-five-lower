import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0368
def c32415 : Cut := ⟨32415,[(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(3767261088295419,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f32415 : AnnotatedLeaf := [⟨⟨35913432126246737,[0, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨20265563660144509,[0, 9, 2, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15878598251536689,[0, 9, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32415 : CornerProof.Search := .done
def c32417 : Cut := ⟨32417,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]⟩
def f32417 : AnnotatedLeaf := [⟨⟨19111941303112486,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19468339388203176,[9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33477313346612273,[9, 8, 5, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t32417 : CornerProof.Search := .done
def c32431 : Cut := ⟨32431,[(9432317002704587,10611356628042660),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-7479166181771017,-6799241983428197),(0,2152720621883097)]⟩
def f32431 : AnnotatedLeaf := [⟨⟨28115369783957473,[9, 8, 5, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10854494973267858,[9, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33087729280702603,[9, 2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t32431 : CornerProof.Search := .done
def c32442 : Cut := ⟨32442,[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f32442 : AnnotatedLeaf := [⟨⟨3091690159424409,[4, 12, 9, 1, 11, 6]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17859175499169993,[4, 7, 9, 1, 11, 6]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨51106728379333533,[4, 7, 9, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t32442 : CornerProof.Search := .done
def c32443 : Cut := ⟨32443,[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f32443 : AnnotatedLeaf := [⟨⟨3091690159424409,[4, 12, 9, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨17859175499169993,[4, 7, 9, 1, 11, 6]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨51106728379333533,[4, 7, 9, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t32443 : CornerProof.Search := .done
def c32444 : Cut := ⟨32444,[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f32444 : AnnotatedLeaf := [⟨⟨18591349109309677,[9, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14164402765209660,[9, 8, 5, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39301842163408598,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t32444 : CornerProof.Search := .done
def c32445 : Cut := ⟨32445,[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]⟩
def f32445 : AnnotatedLeaf := [⟨⟨18591349109309677,[9, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14164402765209660,[9, 8, 5, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨39301842163408598,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t32445 : CornerProof.Search := .done
def c32456 : Cut := ⟨32456,[(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]⟩
def f32456 : AnnotatedLeaf := [⟨⟨21259664082330706,[0, 2, 5, 10, 1, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19380993694726191,[9, 5, 10, 1, 11, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31416936260871038,[9, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t32456 : CornerProof.Search := .done
def c32458 : Cut := ⟨32458,[(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]⟩
def f32458 : AnnotatedLeaf := [⟨⟨4641853794862494,[4, 0, 9, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2316047733623751,[4, 0, 9, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨65099692509441689,[2, 5, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t32458 : CornerProof.Search := .done
def c32460 : Cut := ⟨32460,[(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f32460 : AnnotatedLeaf := [⟨⟨34127286824007626,[4, 7, 12, 9, 2, 10, 1, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17360555323114011,[9, 5, 1, 11, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20569751890806297,[9, 2, 5, 1, 6, 4, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t32460 : CornerProof.Search := .done
def c32462 : Cut := ⟨32462,[(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]⟩
def f32462 : AnnotatedLeaf := [⟨⟨14179414739948363,[4, 7, 0, 9, 5, 10, 1, 11]⟩,(.rotate 7 .terminal)⟩,⟨⟨28283322777062580,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨29594856520916991,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t32462 : CornerProof.Search := .done
def c32464 : Cut := ⟨32464,[(11790396253380733,12969435878718806),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-4079545190056918,-3739583090885509),(0,2152720621883097)]⟩
def f32464 : AnnotatedLeaf := [⟨⟨25903232415585739,[0, 9, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15833490470020724,[0, 9, 2, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨30320871152321471,[4, 7, 0, 9, 2, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t32464 : CornerProof.Search := .done
def c32474 : Cut := ⟨32474,[(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f32474 : AnnotatedLeaf := [⟨⟨48314710525617640,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7685911946758706,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16056971565551588,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32474 : CornerProof.Search := .done
def c32477 : Cut := ⟨32477,[(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,10611356628042660),(-679924198342820,0),(10763603109415485,11564771145270545),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f32477 : AnnotatedLeaf := [⟨⟨17146949736903017,[0, 9, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨17382442457015062,[0, 9, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨37528201844009856,[4, 12, 0, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t32477 : CornerProof.Search := .done
def c32478 : Cut := ⟨32478,[(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,10611356628042660),(-679924198342820,0),(10763603109415485,11564771145270545),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(0,2073082568952380),(2152720621883097,4305441243766194)]⟩
def f32478 : AnnotatedLeaf := [⟨⟨1991651434851621,[4, 0, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11014447339649340,[0, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨59051495263426973,[4, 7, 0, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t32478 : CornerProof.Search := .done
def c32482 : Cut := ⟨32482,[(0,2358079250676146),(121588461362988816,122030601222490594),(3537118876014220,7074237752028440),(-659902725623404,0),(10763603109415485,10898148148283178),(2719696793371278,3553536102651105),(11089157878126963,11798889150603535),(-1319393281808911,0),(2812770344998338,3229080932824645)]⟩
def f32482 : AnnotatedLeaf := [⟨⟨13602857286353741,[4, 12, 0, 10, 1, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨28822035077865324,[4, 0, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨29632701673708869,[4, 12, 0, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t32482 : CornerProof.Search := .done
def c32484 : Cut := ⟨32484,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,10611356628042660),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f32484 : AnnotatedLeaf := [⟨⟨29177580361330576,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8315948305176952,[7, 0, 8, 10, 1, 4]⟩,.terminal⟩,⟨⟨34564065371420407,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t32484 : CornerProof.Search := .done
def c32491 : Cut := ⟨32491,[(0,4716158501352293),(120262041784483484,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(8610882487532388,12023233984457160),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]⟩
def f32491 : AnnotatedLeaf := [⟨⟨4370549243147134,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21620125927494759,[4, 12, 9, 5, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨46066918867286042,[9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32491 : CornerProof.Search := .done
def cuts : List Cut := [c32415,c32417,c32431,c32442,c32443,c32444,c32445,c32456,c32458,c32460,c32462,c32464,c32474,c32477,c32478,c32482,c32484,c32491]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32415,t32415,c32415.box),(f32417,t32417,c32417.box),(f32431,t32431,c32431.box),(f32442,t32442,c32442.box),(f32443,t32443,c32443.box),(f32444,t32444,c32444.box),(f32445,t32445,c32445.box),(f32456,t32456,c32456.box),(f32458,t32458,c32458.box),(f32460,t32460,c32460.box),(f32462,t32462,c32462.box),(f32464,t32464,c32464.box),(f32474,t32474,c32474.box),(f32477,t32477,c32477.box),(f32478,t32478,c32478.box),(f32482,t32482,c32482.box),(f32484,t32484,c32484.box),(f32491,t32491,c32491.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32415 : FifthStrict.CornerKernel.rawCheck f32415 t32415 c32415.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32415 : StrictCut c32415 := physical c32415 f32415 t32415 check32415
theorem check32417 : FifthStrict.CornerKernel.rawCheck f32417 t32417 c32417.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32417 : StrictCut c32417 := physical c32417 f32417 t32417 check32417
theorem check32431 : FifthStrict.CornerKernel.rawCheck f32431 t32431 c32431.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32431 : StrictCut c32431 := physical c32431 f32431 t32431 check32431
theorem check32442 : FifthStrict.CornerKernel.rawCheck f32442 t32442 c32442.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32442 : StrictCut c32442 := physical c32442 f32442 t32442 check32442
theorem check32443 : FifthStrict.CornerKernel.rawCheck f32443 t32443 c32443.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32443 : StrictCut c32443 := physical c32443 f32443 t32443 check32443
theorem check32444 : FifthStrict.CornerKernel.rawCheck f32444 t32444 c32444.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32444 : StrictCut c32444 := physical c32444 f32444 t32444 check32444
theorem check32445 : FifthStrict.CornerKernel.rawCheck f32445 t32445 c32445.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32445 : StrictCut c32445 := physical c32445 f32445 t32445 check32445
theorem check32456 : FifthStrict.CornerKernel.rawCheck f32456 t32456 c32456.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32456 : StrictCut c32456 := physical c32456 f32456 t32456 check32456
theorem check32458 : FifthStrict.CornerKernel.rawCheck f32458 t32458 c32458.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32458 : StrictCut c32458 := physical c32458 f32458 t32458 check32458
theorem check32460 : FifthStrict.CornerKernel.rawCheck f32460 t32460 c32460.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32460 : StrictCut c32460 := physical c32460 f32460 t32460 check32460
theorem check32462 : FifthStrict.CornerKernel.rawCheck f32462 t32462 c32462.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32462 : StrictCut c32462 := physical c32462 f32462 t32462 check32462
theorem check32464 : FifthStrict.CornerKernel.rawCheck f32464 t32464 c32464.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32464 : StrictCut c32464 := physical c32464 f32464 t32464 check32464
theorem check32474 : FifthStrict.CornerKernel.rawCheck f32474 t32474 c32474.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32474 : StrictCut c32474 := physical c32474 f32474 t32474 check32474
theorem check32477 : FifthStrict.CornerKernel.rawCheck f32477 t32477 c32477.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32477 : StrictCut c32477 := physical c32477 f32477 t32477 check32477
theorem check32478 : FifthStrict.CornerKernel.rawCheck f32478 t32478 c32478.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32478 : StrictCut c32478 := physical c32478 f32478 t32478 check32478
theorem check32482 : FifthStrict.CornerKernel.rawCheck f32482 t32482 c32482.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32482 : StrictCut c32482 := physical c32482 f32482 t32482 check32482
theorem check32484 : FifthStrict.CornerKernel.rawCheck f32484 t32484 c32484.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32484 : StrictCut c32484 := physical c32484 f32484 t32484 check32484
theorem check32491 : FifthStrict.CornerKernel.rawCheck f32491 t32491 c32491.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32491 : StrictCut c32491 := physical c32491 f32491 t32491 check32491
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32415
  · exact area32417
  · exact area32431
  · exact area32442
  · exact area32443
  · exact area32444
  · exact area32445
  · exact area32456
  · exact area32458
  · exact area32460
  · exact area32462
  · exact area32464
  · exact area32474
  · exact area32477
  · exact area32478
  · exact area32482
  · exact area32484
  · exact area32491
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0368
