import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0370
def c32588 : Cut := ⟨32588,[(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(5919981710178516,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f32588 : AnnotatedLeaf := [⟨⟨17908708591978896,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨37066134646903330,[0, 9, 8, 3, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17082750799045708,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t32588 : CornerProof.Search := .done
def c32600 : Cut := ⟨32600,[(14148475504056880,15327515129394953),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,2719696793371278),(6545127455317726,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32600 : AnnotatedLeaf := [⟨⟨20643614815805251,[4, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨14951257784988183,[0, 9, 2, 3, 1, 6, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨36462721437134500,[0, 9, 2, 3, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t32600 : CornerProof.Search := .done
def c32601 : Cut := ⟨32601,[(14148475504056880,16506554754733027),(155633230544625685,159170349420639905),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(7534522176590839,8610882487532388),(-339962099171410,0),(0,4305441243766194)]⟩
def f32601 : AnnotatedLeaf := [⟨⟨23417969167751743,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26736518826946513,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21903106043229679,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t32601 : CornerProof.Search := .done
def c32602 : Cut := ⟨32602,[(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32602 : AnnotatedLeaf := [⟨⟨1414191677478647,[0, 9, 8, 10, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨30363557164644375,[0, 9, 8, 10, 3, 1, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40279845195804913,[0, 9, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32602 : CornerProof.Search := .done
def c32605 : Cut := ⟨32605,[(15327515129394953,16506554754733027),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32605 : AnnotatedLeaf := [⟨⟨20643614815805251,[4, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨14951257784988183,[0, 9, 2, 3, 1, 6, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36462721437134500,[0, 9, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32605 : CornerProof.Search := .done
def c32610 : Cut := ⟨32610,[(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-7283681765409469,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(4759469388399736,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f32610 : AnnotatedLeaf := [⟨⟨26261103429956159,[8, 10, 3, 4, 0, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨36889940752064616,[0, 2, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8906549855907160,[0, 7, 2, 10, 3, 6]⟩,(.rotate 5 .terminal)⟩]
def t32610 : CornerProof.Search := .done
def c32612 : Cut := ⟨32612,[(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8261403156448438,-4305441243766195),(5439393586742556,8159090380113834),(-9855516015526949,-8610882487532389),(4759469388399736,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f32612 : AnnotatedLeaf := [⟨⟨26261103429956159,[8, 10, 3, 4, 0, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨36889940752064616,[0, 2, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8906549855907160,[0, 7, 2, 10, 3, 6]⟩,(.rotate 5 .terminal)⟩]
def t32612 : CornerProof.Search := .done
def c32617 : Cut := ⟨32617,[(58951981266903670,63668139768255964),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7252279786503680,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]⟩
def f32617 : AnnotatedLeaf := [⟨⟨25840277615389563,[0, 9, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨38660046247527781,[0, 9, 2, 10, 3, 6]⟩,.terminal⟩,⟨⟨7557270175010591,[0, 9, 8, 10, 3, 4]⟩,.terminal⟩]
def t32617 : CornerProof.Search := .done
def c32621 : Cut := ⟨32621,[(61310060517579817,63668139768255964),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def f32621 : AnnotatedLeaf := [⟨⟨33277530823618420,[0, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13659441579276493,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25120621635033022,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t32621 : CornerProof.Search := .done
def c32628 : Cut := ⟨32628,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,7958517471031995),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f32628 : AnnotatedLeaf := [⟨⟨11527753634476032,[2, 10, 3, 6, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨31251272001874085,[0, 9, 8, 10, 3, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨29278568401577817,[0, 9, 8, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t32628 : CornerProof.Search := .done
def c32633 : Cut := ⟨32633,[(64847179393594037,66026219018932111),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(12440645612320366,14958332363542030),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-30233925306433)]⟩
def f32633 : AnnotatedLeaf := [⟨⟨7791221518685841,[0, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27118756837316798,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37147615681925296,[2, 1, 6, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t32633 : CornerProof.Search := .done
def c32637 : Cut := ⟨32637,[(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(5381801554707742,5650891632443129)]⟩
def f32637 : AnnotatedLeaf := [⟨⟨19339652091298810,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨26027569235250065,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨26690372711379059,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32637 : CornerProof.Search := .done
def c32641 : Cut := ⟨32641,[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f32641 : AnnotatedLeaf := [⟨⟨1924185206590602,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨38482398087920105,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨31651010743417228,[0, 9, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32641 : CornerProof.Search := .done
def c32651 : Cut := ⟨32651,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]⟩
def f32651 : AnnotatedLeaf := [⟨⟨8668133678479269,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨50110582027561265,[0, 9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨13278878331887400,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩]
def t32651 : CornerProof.Search := .done
def c32653 : Cut := ⟨32653,[(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(2719696793371278,8159090380113834),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]⟩
def f32653 : AnnotatedLeaf := [⟨⟨34417980777241901,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨18167186045173086,[4, 0, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19472427215512947,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t32653 : CornerProof.Search := .done
def c32654 : Cut := ⟨32654,[(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(1076360310941548,2152720621883097)]⟩
def f32654 : AnnotatedLeaf := [⟨⟨1749068463659026,[0, 9, 8, 5, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26012554378207600,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨44295971196061309,[0, 9, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32654 : CornerProof.Search := .done
def c32657 : Cut := ⟨32657,[(0,4716158501352293),(127336279536511924,134410517288540364),(0,14148475504056880),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]⟩
def f32657 : AnnotatedLeaf := [⟨⟨775008102025333,[0, 8, 3, 11, 4]⟩,.terminal⟩,⟨⟨56990052316822271,[0, 8, 3, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨14292533619080331,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t32657 : CornerProof.Search := .done
def c32659 : Cut := ⟨32659,[(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]⟩
def f32659 : AnnotatedLeaf := [⟨⟨19339652091298810,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨26027569235250065,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨26690372711379059,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t32659 : CornerProof.Search := .done
def cuts : List Cut := [c32588,c32600,c32601,c32602,c32605,c32610,c32612,c32617,c32621,c32628,c32633,c32637,c32641,c32651,c32653,c32654,c32657,c32659]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32588,t32588,c32588.box),(f32600,t32600,c32600.box),(f32601,t32601,c32601.box),(f32602,t32602,c32602.box),(f32605,t32605,c32605.box),(f32610,t32610,c32610.box),(f32612,t32612,c32612.box),(f32617,t32617,c32617.box),(f32621,t32621,c32621.box),(f32628,t32628,c32628.box),(f32633,t32633,c32633.box),(f32637,t32637,c32637.box),(f32641,t32641,c32641.box),(f32651,t32651,c32651.box),(f32653,t32653,c32653.box),(f32654,t32654,c32654.box),(f32657,t32657,c32657.box),(f32659,t32659,c32659.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32588 : FifthStrict.CornerKernel.rawCheck f32588 t32588 c32588.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32588 : StrictCut c32588 := physical c32588 f32588 t32588 check32588
theorem check32600 : FifthStrict.CornerKernel.rawCheck f32600 t32600 c32600.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32600 : StrictCut c32600 := physical c32600 f32600 t32600 check32600
theorem check32601 : FifthStrict.CornerKernel.rawCheck f32601 t32601 c32601.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32601 : StrictCut c32601 := physical c32601 f32601 t32601 check32601
theorem check32602 : FifthStrict.CornerKernel.rawCheck f32602 t32602 c32602.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32602 : StrictCut c32602 := physical c32602 f32602 t32602 check32602
theorem check32605 : FifthStrict.CornerKernel.rawCheck f32605 t32605 c32605.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32605 : StrictCut c32605 := physical c32605 f32605 t32605 check32605
theorem check32610 : FifthStrict.CornerKernel.rawCheck f32610 t32610 c32610.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32610 : StrictCut c32610 := physical c32610 f32610 t32610 check32610
theorem check32612 : FifthStrict.CornerKernel.rawCheck f32612 t32612 c32612.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32612 : StrictCut c32612 := physical c32612 f32612 t32612 check32612
theorem check32617 : FifthStrict.CornerKernel.rawCheck f32617 t32617 c32617.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32617 : StrictCut c32617 := physical c32617 f32617 t32617 check32617
theorem check32621 : FifthStrict.CornerKernel.rawCheck f32621 t32621 c32621.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32621 : StrictCut c32621 := physical c32621 f32621 t32621 check32621
theorem check32628 : FifthStrict.CornerKernel.rawCheck f32628 t32628 c32628.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32628 : StrictCut c32628 := physical c32628 f32628 t32628 check32628
theorem check32633 : FifthStrict.CornerKernel.rawCheck f32633 t32633 c32633.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32633 : StrictCut c32633 := physical c32633 f32633 t32633 check32633
theorem check32637 : FifthStrict.CornerKernel.rawCheck f32637 t32637 c32637.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32637 : StrictCut c32637 := physical c32637 f32637 t32637 check32637
theorem check32641 : FifthStrict.CornerKernel.rawCheck f32641 t32641 c32641.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32641 : StrictCut c32641 := physical c32641 f32641 t32641 check32641
theorem check32651 : FifthStrict.CornerKernel.rawCheck f32651 t32651 c32651.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32651 : StrictCut c32651 := physical c32651 f32651 t32651 check32651
theorem check32653 : FifthStrict.CornerKernel.rawCheck f32653 t32653 c32653.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32653 : StrictCut c32653 := physical c32653 f32653 t32653 check32653
theorem check32654 : FifthStrict.CornerKernel.rawCheck f32654 t32654 c32654.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32654 : StrictCut c32654 := physical c32654 f32654 t32654 check32654
theorem check32657 : FifthStrict.CornerKernel.rawCheck f32657 t32657 c32657.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32657 : StrictCut c32657 := physical c32657 f32657 t32657 check32657
theorem check32659 : FifthStrict.CornerKernel.rawCheck f32659 t32659 c32659.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32659 : StrictCut c32659 := physical c32659 f32659 t32659 check32659
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32588
  · exact area32600
  · exact area32601
  · exact area32602
  · exact area32605
  · exact area32610
  · exact area32612
  · exact area32617
  · exact area32621
  · exact area32628
  · exact area32633
  · exact area32637
  · exact area32641
  · exact area32651
  · exact area32653
  · exact area32654
  · exact area32657
  · exact area32659
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0370
