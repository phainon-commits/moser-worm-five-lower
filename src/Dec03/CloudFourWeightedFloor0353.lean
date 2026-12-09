import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0353
def c30577 : Cut := ⟨30577,[(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f30577 : AnnotatedLeaf := [⟨⟨13154471773750925,[5, 10, 1, 4, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31152000375489531,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27751121888687479,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t30577 : CornerProof.Search := .done
def c30583 : Cut := ⟨30583,[(63668139768255964,64847179393594037),(84890853024341283,86659412462348393),(6189958033024885,7074237752028440),(17678029156913308,17848010206499012),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-10763603109415486,-9687242798473938),(4079545190056917,4419507289228326),(-2152720621883098,-1614540466412324)]⟩
def f30583 : AnnotatedLeaf := [⟨⟨6816920125175099,[0, 5, 10, 3, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨48543813922609226,[0, 9, 5, 10, 3, 11, 7, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16696859990143609,[0, 2, 10, 3, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t30583 : CornerProof.Search := .done
def c30597 : Cut := ⟨30597,[(66026219018932111,68384298269608258),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-14927044055490837,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30597 : AnnotatedLeaf := [⟨⟨5977033598488422,[0, 9, 5, 3, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18717041764663420,[0, 2, 3, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨47363518674776093,[0, 9, 8, 5, 3, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30597 : CornerProof.Search := .done
def c30599 : Cut := ⟨30599,[(66026219018932111,68384298269608258),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-11839963420357035),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]⟩
def f30599 : AnnotatedLeaf := [⟨⟨27358800859183466,[5, 10, 3, 7, 0, 9, 2]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨18972655847334616,[0, 5, 3, 11, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨25726137331409852,[0, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t30599 : CornerProof.Search := .done
def c30604 : Cut := ⟨30604,[(67205258644270184,68384298269608258),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30604 : AnnotatedLeaf := [⟨⟨167399446667707,[0, 9, 2, 5, 1, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨40067781097423326,[0, 9, 2, 5, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31822413493836901,[0, 8, 2, 5, 10, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t30604 : CornerProof.Search := .done
def c30609 : Cut := ⟨30609,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f30609 : AnnotatedLeaf := [⟨⟨5702540786467259,[7, 0, 2, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11893452781217704,[7, 0, 2, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨54461600470242971,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t30609 : CornerProof.Search := .done
def c30610 : Cut := ⟨30610,[(0,2358079250676146),(120262041784483484,122030601222490594),(5305678314021330,10611356628042660),(-14958332363542032,-14278408165199213),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f30610 : AnnotatedLeaf := [⟨⟨2961005281898124,[7, 0, 2, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨15667271831146516,[9, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨53429316924883295,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩]
def t30610 : CornerProof.Search := .done
def c30612 : Cut := ⟨30612,[(0,2358079250676146),(120262041784483484,122030601222490594),(5305678314021330,10611356628042660),(-12918559768513574,-12238635570170754),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f30612 : AnnotatedLeaf := [⟨⟨2961005281898124,[7, 0, 2, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨15667271831146516,[9, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨53429316924883295,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩]
def t30612 : CornerProof.Search := .done
def c30615 : Cut := ⟨30615,[(0,2358079250676146),(125567720098504814,127336279536511924),(0,14148475504056880),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(526140052082976,6458161865649291)]⟩
def f30615 : AnnotatedLeaf := [⟨⟨41377970895091336,[7, 0, 2, 8, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17896910331785399,[2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12782712811051199,[7, 0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t30615 : CornerProof.Search := .done
def c30627 : Cut := ⟨30627,[(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(1076360310941548,4305441243766194)]⟩
def f30627 : AnnotatedLeaf := [⟨⟨17159437606180166,[4, 7, 0, 2, 8, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨10636221279942305,[4, 7, 0, 2, 8, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨44261935151805464,[9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30627 : CornerProof.Search := .done
def c30646 : Cut := ⟨30646,[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f30646 : AnnotatedLeaf := [⟨⟨32142727617934322,[2, 8, 5, 10, 1, 6, 4, 9]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21010368030515124,[2, 5, 10, 1, 6, 4, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18904498389478489,[2, 1, 11, 6, 4, 7, 9]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t30646 : CornerProof.Search := .done
def c30648 : Cut := ⟨30648,[(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(2152720621883097,4305441243766194),(-20397725950284588,-19037877553598949),(4305441243766194,7909271385327952),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]⟩
def f30648 : AnnotatedLeaf := [⟨⟨8942995289934851,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25651246360716759,[9, 8, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨37463352387276324,[9, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30648 : CornerProof.Search := .done
def c30666 : Cut := ⟨30666,[(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-16964742742890892,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f30666 : AnnotatedLeaf := [⟨⟨5575376282697697,[0, 9, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21414570039228930,[2, 1, 11, 6, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨45067647716001307,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t30666 : CornerProof.Search := .done
def c30667 : Cut := ⟨30667,[(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f30667 : AnnotatedLeaf := [⟨⟨5575376282697697,[0, 9, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21414570039228930,[2, 1, 11, 6, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨45067647716001307,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t30667 : CornerProof.Search := .done
def c30675 : Cut := ⟨30675,[(0,1179039625338073),(116724922908469264,120262041784483484),(3537118876014220,10611356628042660),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f30675 : AnnotatedLeaf := [⟨⟨22344185082256423,[4, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12594980381265631,[9, 10, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨37118428574405880,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t30675 : CornerProof.Search := .done
def c30679 : Cut := ⟨30679,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(-2719696793371279,0),(56576740534819,4305441243766194)]⟩
def f30679 : AnnotatedLeaf := [⟨⟨30551310761594013,[0, 9, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14339277106394892,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27167006169939030,[0, 9, 2, 5, 10, 1, 6, 4]⟩,(.rotate 7 .terminal)⟩]
def t30679 : CornerProof.Search := .done
def c30680 : Cut := ⟨30680,[(0,1179039625338073),(120262041784483484,123799160660497704),(0,7074237752028440),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]⟩
def f30680 : AnnotatedLeaf := [⟨⟨19502472061692626,[0, 2, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨28407768403693903,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24147353572541406,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t30680 : CornerProof.Search := .done
def c30684 : Cut := ⟨30684,[(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(6458161865649291,7534522176590839),(-6799241983428197,-5439393586742557),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f30684 : AnnotatedLeaf := [⟨⟨968179667583475,[7, 12, 0, 2, 3, 10, 1, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨26562571263973225,[0, 9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨44526843106371235,[0, 9, 8, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t30684 : CornerProof.Search := .done
def cuts : List Cut := [c30577,c30583,c30597,c30599,c30604,c30609,c30610,c30612,c30615,c30627,c30646,c30648,c30666,c30667,c30675,c30679,c30680,c30684]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30577,t30577,c30577.box),(f30583,t30583,c30583.box),(f30597,t30597,c30597.box),(f30599,t30599,c30599.box),(f30604,t30604,c30604.box),(f30609,t30609,c30609.box),(f30610,t30610,c30610.box),(f30612,t30612,c30612.box),(f30615,t30615,c30615.box),(f30627,t30627,c30627.box),(f30646,t30646,c30646.box),(f30648,t30648,c30648.box),(f30666,t30666,c30666.box),(f30667,t30667,c30667.box),(f30675,t30675,c30675.box),(f30679,t30679,c30679.box),(f30680,t30680,c30680.box),(f30684,t30684,c30684.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30577 : FifthStrict.CornerKernel.rawCheck f30577 t30577 c30577.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30577 : StrictCut c30577 := physical c30577 f30577 t30577 check30577
theorem check30583 : FifthStrict.CornerKernel.rawCheck f30583 t30583 c30583.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30583 : StrictCut c30583 := physical c30583 f30583 t30583 check30583
theorem check30597 : FifthStrict.CornerKernel.rawCheck f30597 t30597 c30597.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30597 : StrictCut c30597 := physical c30597 f30597 t30597 check30597
theorem check30599 : FifthStrict.CornerKernel.rawCheck f30599 t30599 c30599.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30599 : StrictCut c30599 := physical c30599 f30599 t30599 check30599
theorem check30604 : FifthStrict.CornerKernel.rawCheck f30604 t30604 c30604.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30604 : StrictCut c30604 := physical c30604 f30604 t30604 check30604
theorem check30609 : FifthStrict.CornerKernel.rawCheck f30609 t30609 c30609.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30609 : StrictCut c30609 := physical c30609 f30609 t30609 check30609
theorem check30610 : FifthStrict.CornerKernel.rawCheck f30610 t30610 c30610.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30610 : StrictCut c30610 := physical c30610 f30610 t30610 check30610
theorem check30612 : FifthStrict.CornerKernel.rawCheck f30612 t30612 c30612.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30612 : StrictCut c30612 := physical c30612 f30612 t30612 check30612
theorem check30615 : FifthStrict.CornerKernel.rawCheck f30615 t30615 c30615.box = true := check_of_batch batchCheckOK 8 rfl
theorem area30615 : StrictCut c30615 := physical c30615 f30615 t30615 check30615
theorem check30627 : FifthStrict.CornerKernel.rawCheck f30627 t30627 c30627.box = true := check_of_batch batchCheckOK 9 rfl
theorem area30627 : StrictCut c30627 := physical c30627 f30627 t30627 check30627
theorem check30646 : FifthStrict.CornerKernel.rawCheck f30646 t30646 c30646.box = true := check_of_batch batchCheckOK 10 rfl
theorem area30646 : StrictCut c30646 := physical c30646 f30646 t30646 check30646
theorem check30648 : FifthStrict.CornerKernel.rawCheck f30648 t30648 c30648.box = true := check_of_batch batchCheckOK 11 rfl
theorem area30648 : StrictCut c30648 := physical c30648 f30648 t30648 check30648
theorem check30666 : FifthStrict.CornerKernel.rawCheck f30666 t30666 c30666.box = true := check_of_batch batchCheckOK 12 rfl
theorem area30666 : StrictCut c30666 := physical c30666 f30666 t30666 check30666
theorem check30667 : FifthStrict.CornerKernel.rawCheck f30667 t30667 c30667.box = true := check_of_batch batchCheckOK 13 rfl
theorem area30667 : StrictCut c30667 := physical c30667 f30667 t30667 check30667
theorem check30675 : FifthStrict.CornerKernel.rawCheck f30675 t30675 c30675.box = true := check_of_batch batchCheckOK 14 rfl
theorem area30675 : StrictCut c30675 := physical c30675 f30675 t30675 check30675
theorem check30679 : FifthStrict.CornerKernel.rawCheck f30679 t30679 c30679.box = true := check_of_batch batchCheckOK 15 rfl
theorem area30679 : StrictCut c30679 := physical c30679 f30679 t30679 check30679
theorem check30680 : FifthStrict.CornerKernel.rawCheck f30680 t30680 c30680.box = true := check_of_batch batchCheckOK 16 rfl
theorem area30680 : StrictCut c30680 := physical c30680 f30680 t30680 check30680
theorem check30684 : FifthStrict.CornerKernel.rawCheck f30684 t30684 c30684.box = true := check_of_batch batchCheckOK 17 rfl
theorem area30684 : StrictCut c30684 := physical c30684 f30684 t30684 check30684
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30577
  · exact area30583
  · exact area30597
  · exact area30599
  · exact area30604
  · exact area30609
  · exact area30610
  · exact area30612
  · exact area30615
  · exact area30627
  · exact area30646
  · exact area30648
  · exact area30666
  · exact area30667
  · exact area30675
  · exact area30679
  · exact area30680
  · exact area30684
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0353
