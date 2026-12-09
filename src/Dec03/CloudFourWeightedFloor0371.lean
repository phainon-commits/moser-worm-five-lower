import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0371
def c32668 : Cut := ⟨32668,[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]⟩
def f32668 : AnnotatedLeaf := [⟨⟨5776422512721835,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12561821685117990,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨53719349840088110,[0, 9, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t32668 : CornerProof.Search := .done
def c32670 : Cut := ⟨32670,[(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(8159090380113834,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f32670 : AnnotatedLeaf := [⟨⟨52224213708408164,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9890820840007792,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨9942559489511978,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t32670 : CornerProof.Search := .done
def c32671 : Cut := ⟨32671,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742)]⟩
def f32671 : AnnotatedLeaf := [⟨⟨34417980777241901,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨18167186045173086,[4, 0, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19472427215512947,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t32671 : CornerProof.Search := .done
def c32675 : Cut := ⟨32675,[(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]⟩
def f32675 : AnnotatedLeaf := [⟨⟨19277812552325837,[0, 8, 5, 3, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 8 true) (.cut 0 2 true (.side 8 true) .terminal .terminal) .terminal)⟩,⟨⟨20783402224783189,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31996379260818909,[0, 9, 2, 5, 3, 10, 1, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32675 : CornerProof.Search := .done
def c32680 : Cut := ⟨32680,[(9432317002704587,10611356628042660),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,3399620991714097),(2152720621883097,4305441243766194)]⟩
def f32680 : AnnotatedLeaf := [⟨⟨3504206194348679,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨5872565651573739,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨62680822192005517,[0, 8, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩]
def t32680 : CornerProof.Search := .done
def c32681 : Cut := ⟨32681,[(9432317002704587,11790396253380733),(123799160660497704,134410517288540364),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]⟩
def f32681 : AnnotatedLeaf := [⟨⟨19889269156037691,[0, 9, 8, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨31149580465308955,[0, 9, 8, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 7 true (.side 8 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨21018744416581289,[8, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩]
def t32681 : CornerProof.Search := .done
def c32682 : Cut := ⟨32682,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]⟩
def f32682 : AnnotatedLeaf := [⟨⟨14229309435672858,[4, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19277199918661326,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38551084683593750,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t32682 : CornerProof.Search := .done
def c32686 : Cut := ⟨32686,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]⟩
def f32686 : AnnotatedLeaf := [⟨⟨14229309435672858,[4, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19277199918661326,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38551084683593750,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t32686 : CornerProof.Search := .done
def c32687 : Cut := ⟨32687,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(3229080932824645,3498171010560032)]⟩
def f32687 : AnnotatedLeaf := [⟨⟨8549567599901604,[0, 2, 3, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨27282534813423347,[2, 3, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨36225491624602983,[0, 8, 1, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32687 : CornerProof.Search := .done
def c32688 : Cut := ⟨32688,[(9432317002704587,11790396253380733),(130873398412526144,141484755040568805),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,3229080932824645)]⟩
def f32688 : AnnotatedLeaf := [⟨⟨15322040367288695,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17252138043585297,[0, 9, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨39483415627053942,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t32688 : CornerProof.Search := .done
def c32690 : Cut := ⟨32690,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f32690 : AnnotatedLeaf := [⟨⟨14229309435672858,[4, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19277199918661326,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38551084683593750,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t32690 : CornerProof.Search := .done
def c32692 : Cut := ⟨32692,[(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(3229080932824645,3767261088295419)]⟩
def f32692 : AnnotatedLeaf := [⟨⟨34845626817243909,[0, 9, 2, 1, 11, 6, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37029854189774526,[0, 8, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨182113030909500,[0, 8, 3, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t32692 : CornerProof.Search := .done
def c32693 : Cut := ⟨32693,[(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,14365198024410186),(0,1359848396685639),(3229080932824645,3767261088295419)]⟩
def f32693 : AnnotatedLeaf := [⟨⟨34845626817243909,[0, 9, 2, 1, 11, 6, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37029854189774526,[0, 8, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨182113030909500,[0, 8, 3, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t32693 : CornerProof.Search := .done
def c32694 : Cut := ⟨32694,[(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,14366621161892436),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419)]⟩
def f32694 : AnnotatedLeaf := [⟨⟨34845626817243909,[0, 9, 2, 1, 11, 6, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨37029854189774526,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨182113030909500,[0, 8, 3, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t32694 : CornerProof.Search := .done
def c32705 : Cut := ⟨32705,[(58951981266903670,63668139768255964),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-7534522176590841,-6996342021120067),(5099431487571146,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f32705 : AnnotatedLeaf := [⟨⟨20869452755064936,[0, 9, 7, 2, 3, 1, 4, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22619982546731052,[0, 9, 7, 2, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28568158736131947,[0, 9, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32705 : CornerProof.Search := .done
def c32706 : Cut := ⟨32706,[(58951981266903670,63668139768255964),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(5099431487571146,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f32706 : AnnotatedLeaf := [⟨⟨50731953827648960,[0, 7, 2, 1, 11, 4, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8077907476346630,[0, 9, 7, 2, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13247732733932344,[0, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t32706 : CornerProof.Search := .done
def c32715 : Cut := ⟨32715,[(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def f32715 : AnnotatedLeaf := [⟨⟨3699788446908531,[0, 7, 8, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28026748238720452,[2, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40331057352298951,[0, 7, 8, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t32715 : CornerProof.Search := .done
def c32719 : Cut := ⟨32719,[(0,2358079250676146),(116724922908469264,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]⟩
def f32719 : AnnotatedLeaf := [⟨⟨8933030003976752,[0, 8, 5, 12, 1, 9, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14828415136765413,[0, 8, 12, 1, 9, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨48296148897185769,[0, 2, 5, 12, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t32719 : CornerProof.Search := .done
def cuts : List Cut := [c32668,c32670,c32671,c32675,c32680,c32681,c32682,c32686,c32687,c32688,c32690,c32692,c32693,c32694,c32705,c32706,c32715,c32719]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32668,t32668,c32668.box),(f32670,t32670,c32670.box),(f32671,t32671,c32671.box),(f32675,t32675,c32675.box),(f32680,t32680,c32680.box),(f32681,t32681,c32681.box),(f32682,t32682,c32682.box),(f32686,t32686,c32686.box),(f32687,t32687,c32687.box),(f32688,t32688,c32688.box),(f32690,t32690,c32690.box),(f32692,t32692,c32692.box),(f32693,t32693,c32693.box),(f32694,t32694,c32694.box),(f32705,t32705,c32705.box),(f32706,t32706,c32706.box),(f32715,t32715,c32715.box),(f32719,t32719,c32719.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32668 : FifthStrict.CornerKernel.rawCheck f32668 t32668 c32668.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32668 : StrictCut c32668 := physical c32668 f32668 t32668 check32668
theorem check32670 : FifthStrict.CornerKernel.rawCheck f32670 t32670 c32670.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32670 : StrictCut c32670 := physical c32670 f32670 t32670 check32670
theorem check32671 : FifthStrict.CornerKernel.rawCheck f32671 t32671 c32671.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32671 : StrictCut c32671 := physical c32671 f32671 t32671 check32671
theorem check32675 : FifthStrict.CornerKernel.rawCheck f32675 t32675 c32675.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32675 : StrictCut c32675 := physical c32675 f32675 t32675 check32675
theorem check32680 : FifthStrict.CornerKernel.rawCheck f32680 t32680 c32680.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32680 : StrictCut c32680 := physical c32680 f32680 t32680 check32680
theorem check32681 : FifthStrict.CornerKernel.rawCheck f32681 t32681 c32681.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32681 : StrictCut c32681 := physical c32681 f32681 t32681 check32681
theorem check32682 : FifthStrict.CornerKernel.rawCheck f32682 t32682 c32682.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32682 : StrictCut c32682 := physical c32682 f32682 t32682 check32682
theorem check32686 : FifthStrict.CornerKernel.rawCheck f32686 t32686 c32686.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32686 : StrictCut c32686 := physical c32686 f32686 t32686 check32686
theorem check32687 : FifthStrict.CornerKernel.rawCheck f32687 t32687 c32687.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32687 : StrictCut c32687 := physical c32687 f32687 t32687 check32687
theorem check32688 : FifthStrict.CornerKernel.rawCheck f32688 t32688 c32688.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32688 : StrictCut c32688 := physical c32688 f32688 t32688 check32688
theorem check32690 : FifthStrict.CornerKernel.rawCheck f32690 t32690 c32690.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32690 : StrictCut c32690 := physical c32690 f32690 t32690 check32690
theorem check32692 : FifthStrict.CornerKernel.rawCheck f32692 t32692 c32692.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32692 : StrictCut c32692 := physical c32692 f32692 t32692 check32692
theorem check32693 : FifthStrict.CornerKernel.rawCheck f32693 t32693 c32693.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32693 : StrictCut c32693 := physical c32693 f32693 t32693 check32693
theorem check32694 : FifthStrict.CornerKernel.rawCheck f32694 t32694 c32694.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32694 : StrictCut c32694 := physical c32694 f32694 t32694 check32694
theorem check32705 : FifthStrict.CornerKernel.rawCheck f32705 t32705 c32705.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32705 : StrictCut c32705 := physical c32705 f32705 t32705 check32705
theorem check32706 : FifthStrict.CornerKernel.rawCheck f32706 t32706 c32706.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32706 : StrictCut c32706 := physical c32706 f32706 t32706 check32706
theorem check32715 : FifthStrict.CornerKernel.rawCheck f32715 t32715 c32715.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32715 : StrictCut c32715 := physical c32715 f32715 t32715 check32715
theorem check32719 : FifthStrict.CornerKernel.rawCheck f32719 t32719 c32719.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32719 : StrictCut c32719 := physical c32719 f32719 t32719 check32719
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32668
  · exact area32670
  · exact area32671
  · exact area32675
  · exact area32680
  · exact area32681
  · exact area32682
  · exact area32686
  · exact area32687
  · exact area32688
  · exact area32690
  · exact area32692
  · exact area32693
  · exact area32694
  · exact area32705
  · exact area32706
  · exact area32715
  · exact area32719
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0371
