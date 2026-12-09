import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0355
def c30825 : Cut := ⟨30825,[(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(4079545190056917,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]⟩
def f30825 : AnnotatedLeaf := [⟨⟨11854274130590560,[0, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7254974740520,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨60196064932596854,[0, 8, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 8 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t30825 : CornerProof.Search := .done
def c30835 : Cut := ⟨30835,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]⟩
def f30835 : AnnotatedLeaf := [⟨⟨17656324004466001,[0, 9, 8, 5, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20916458157441292,[0, 9, 2, 3, 1, 4, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨33484811876020642,[0, 9, 8, 10, 3, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩]
def t30835 : CornerProof.Search := .done
def c30837 : Cut := ⟨30837,[(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f30837 : AnnotatedLeaf := [⟨⟨214828547697006,[0, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨40804380268816038,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31038385221414891,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t30837 : CornerProof.Search := .done
def c30838 : Cut := ⟨30838,[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f30838 : AnnotatedLeaf := [⟨⟨33996349816959803,[0, 9, 8, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14977390840560325,[0, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23083853380407807,[0, 9, 2, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t30838 : CornerProof.Search := .done
def c30839 : Cut := ⟨30839,[(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(0,21222713256085320),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f30839 : AnnotatedLeaf := [⟨⟨6790569239496181,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨50896349676298745,[8, 3, 1, 6, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨14370675122133008,[0, 8, 2, 3, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t30839 : CornerProof.Search := .done
def c30844 : Cut := ⟨30844,[(16506554754733027,17096074567402063),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4843621399236968,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f30844 : AnnotatedLeaf := [⟨⟨11799020727770247,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12713333237495691,[4, 0, 9, 8, 1]⟩,.terminal⟩,⟨⟨47545240072661997,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t30844 : CornerProof.Search := .done
def c30858 : Cut := ⟨30858,[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f30858 : AnnotatedLeaf := [⟨⟨46780363411698575,[0, 9, 8, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11700459846242011,[0, 8, 1, 11, 6, 4, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨13576770779987348,[0, 8, 1, 3, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t30858 : CornerProof.Search := .done
def c30860 : Cut := ⟨30860,[(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-8610882487532389,-5159003797398111),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]⟩
def f30860 : AnnotatedLeaf := [⟨⟨12197029131253514,[0, 7, 8, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨25956730089026454,[0, 2, 10, 1, 6]⟩,.terminal⟩,⟨⟨33903834817647966,[0, 7, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t30860 : CornerProof.Search := .done
def c30865 : Cut := ⟨30865,[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,4079545190056917),(0,4305441243766194)]⟩
def f30865 : AnnotatedLeaf := [⟨⟨14555359614898706,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨21908736573478946,[0, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨35593497849550283,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩]
def t30865 : CornerProof.Search := .done
def c30873 : Cut := ⟨30873,[(0,4716158501352293),(129104838974519034,130873398412526144),(3537118876014220,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(0,2719696793371278),(0,2152720621883097)]⟩
def f30873 : AnnotatedLeaf := [⟨⟨33239464343175188,[0, 9, 8, 5, 3, 11, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30294745302508734,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8523384392244013,[0, 9, 8, 5, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t30873 : CornerProof.Search := .done
def c30876 : Cut := ⟨30876,[(2358079250676146,4716158501352293),(120262041784483484,134410517288540364),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]⟩
def f30876 : AnnotatedLeaf := [⟨⟨16106670464736110,[0, 8, 5, 3, 1, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨24716462432640328,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31234461140551497,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t30876 : CornerProof.Search := .done
def c30882 : Cut := ⟨30882,[(4716158501352293,5895198126690366),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,5439393586742556),(-2152720621883098,0)]⟩
def f30882 : AnnotatedLeaf := [⟨⟨20730380064631880,[0, 9, 8, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29837810991226635,[0, 8, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨21489402982069419,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t30882 : CornerProof.Search := .done
def c30887 : Cut := ⟨30887,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]⟩
def f30887 : AnnotatedLeaf := [⟨⟨19742180314913258,[0, 9, 2, 10, 3, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨29430289975931581,[0, 9, 8, 10, 3, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨22885123747083096,[0, 9, 8, 2, 10, 3, 1, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t30887 : CornerProof.Search := .done
def c30892 : Cut := ⟨30892,[(11790396253380733,14148475504056880),(130873398412526144,137947636164554584),(7074237752028440,8842797190035550),(10198862975142293,10878787173485113),(7534522176590839,8610882487532388),(2719696793371278,8159090380113834),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]⟩
def f30892 : AnnotatedLeaf := [⟨⟨23497724458387960,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨13081298511984507,[0, 8, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨35478571067555467,[4, 0, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t30892 : CornerProof.Search := .done
def c30896 : Cut := ⟨30896,[(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,9518938776799473),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30896 : AnnotatedLeaf := [⟨⟨355607901514470,[0, 7, 8, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1110996018494977,[0, 2, 3, 5, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨70590990117918488,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t30896 : CornerProof.Search := .done
def c30897 : Cut := ⟨30897,[(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30897 : AnnotatedLeaf := [⟨⟨39779587366308973,[0, 9, 2, 3, 5, 4, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨25724049776577029,[0, 7, 8, 3, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6553956895041932,[0, 9, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩]
def t30897 : CornerProof.Search := .done
def c30917 : Cut := ⟨30917,[(63668139768255964,66026219018932111),(213995691998860318,214879971717863873),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f30917 : AnnotatedLeaf := [⟨⟨6824740535856036,[0, 9, 7, 2, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19817949215589929,[0, 9, 7, 2, 8, 1, 11, 5, 6, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨45414904286481970,[0, 9, 7, 2, 8, 10, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t30917 : CornerProof.Search := .done
def c30922 : Cut := ⟨30922,[(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f30922 : AnnotatedLeaf := [⟨⟨203528187569602,[0, 2, 10, 11, 1, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨41938563340208510,[0, 8, 10, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29915502510149823,[0, 9, 8, 10, 11, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t30922 : CornerProof.Search := .done
def cuts : List Cut := [c30825,c30835,c30837,c30838,c30839,c30844,c30858,c30860,c30865,c30873,c30876,c30882,c30887,c30892,c30896,c30897,c30917,c30922]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30825,t30825,c30825.box),(f30835,t30835,c30835.box),(f30837,t30837,c30837.box),(f30838,t30838,c30838.box),(f30839,t30839,c30839.box),(f30844,t30844,c30844.box),(f30858,t30858,c30858.box),(f30860,t30860,c30860.box),(f30865,t30865,c30865.box),(f30873,t30873,c30873.box),(f30876,t30876,c30876.box),(f30882,t30882,c30882.box),(f30887,t30887,c30887.box),(f30892,t30892,c30892.box),(f30896,t30896,c30896.box),(f30897,t30897,c30897.box),(f30917,t30917,c30917.box),(f30922,t30922,c30922.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30825 : FifthStrict.CornerKernel.rawCheck f30825 t30825 c30825.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30825 : StrictCut c30825 := physical c30825 f30825 t30825 check30825
theorem check30835 : FifthStrict.CornerKernel.rawCheck f30835 t30835 c30835.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30835 : StrictCut c30835 := physical c30835 f30835 t30835 check30835
theorem check30837 : FifthStrict.CornerKernel.rawCheck f30837 t30837 c30837.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30837 : StrictCut c30837 := physical c30837 f30837 t30837 check30837
theorem check30838 : FifthStrict.CornerKernel.rawCheck f30838 t30838 c30838.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30838 : StrictCut c30838 := physical c30838 f30838 t30838 check30838
theorem check30839 : FifthStrict.CornerKernel.rawCheck f30839 t30839 c30839.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30839 : StrictCut c30839 := physical c30839 f30839 t30839 check30839
theorem check30844 : FifthStrict.CornerKernel.rawCheck f30844 t30844 c30844.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30844 : StrictCut c30844 := physical c30844 f30844 t30844 check30844
theorem check30858 : FifthStrict.CornerKernel.rawCheck f30858 t30858 c30858.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30858 : StrictCut c30858 := physical c30858 f30858 t30858 check30858
theorem check30860 : FifthStrict.CornerKernel.rawCheck f30860 t30860 c30860.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30860 : StrictCut c30860 := physical c30860 f30860 t30860 check30860
theorem check30865 : FifthStrict.CornerKernel.rawCheck f30865 t30865 c30865.box = true := check_of_batch batchCheckOK 8 rfl
theorem area30865 : StrictCut c30865 := physical c30865 f30865 t30865 check30865
theorem check30873 : FifthStrict.CornerKernel.rawCheck f30873 t30873 c30873.box = true := check_of_batch batchCheckOK 9 rfl
theorem area30873 : StrictCut c30873 := physical c30873 f30873 t30873 check30873
theorem check30876 : FifthStrict.CornerKernel.rawCheck f30876 t30876 c30876.box = true := check_of_batch batchCheckOK 10 rfl
theorem area30876 : StrictCut c30876 := physical c30876 f30876 t30876 check30876
theorem check30882 : FifthStrict.CornerKernel.rawCheck f30882 t30882 c30882.box = true := check_of_batch batchCheckOK 11 rfl
theorem area30882 : StrictCut c30882 := physical c30882 f30882 t30882 check30882
theorem check30887 : FifthStrict.CornerKernel.rawCheck f30887 t30887 c30887.box = true := check_of_batch batchCheckOK 12 rfl
theorem area30887 : StrictCut c30887 := physical c30887 f30887 t30887 check30887
theorem check30892 : FifthStrict.CornerKernel.rawCheck f30892 t30892 c30892.box = true := check_of_batch batchCheckOK 13 rfl
theorem area30892 : StrictCut c30892 := physical c30892 f30892 t30892 check30892
theorem check30896 : FifthStrict.CornerKernel.rawCheck f30896 t30896 c30896.box = true := check_of_batch batchCheckOK 14 rfl
theorem area30896 : StrictCut c30896 := physical c30896 f30896 t30896 check30896
theorem check30897 : FifthStrict.CornerKernel.rawCheck f30897 t30897 c30897.box = true := check_of_batch batchCheckOK 15 rfl
theorem area30897 : StrictCut c30897 := physical c30897 f30897 t30897 check30897
theorem check30917 : FifthStrict.CornerKernel.rawCheck f30917 t30917 c30917.box = true := check_of_batch batchCheckOK 16 rfl
theorem area30917 : StrictCut c30917 := physical c30917 f30917 t30917 check30917
theorem check30922 : FifthStrict.CornerKernel.rawCheck f30922 t30922 c30922.box = true := check_of_batch batchCheckOK 17 rfl
theorem area30922 : StrictCut c30922 := physical c30922 f30922 t30922 check30922
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30825
  · exact area30835
  · exact area30837
  · exact area30838
  · exact area30839
  · exact area30844
  · exact area30858
  · exact area30860
  · exact area30865
  · exact area30873
  · exact area30876
  · exact area30882
  · exact area30887
  · exact area30892
  · exact area30896
  · exact area30897
  · exact area30917
  · exact area30922
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0355
