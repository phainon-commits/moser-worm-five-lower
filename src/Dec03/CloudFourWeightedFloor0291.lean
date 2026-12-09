import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0291
def c17221 : Cut := ⟨17221,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f17221 : AnnotatedLeaf := [⟨⟨15405430948138695,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26232438316354681,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨30419724773434559,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t17221 : CornerProof.Search := .done
def c17226 : Cut := ⟨17226,[(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f17226 : AnnotatedLeaf := [⟨⟨15195218800804379,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨19226682448378245,[0, 8, 5, 3, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨37635692788745311,[0, 8, 5, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t17226 : CornerProof.Search := .done
def c17229 : Cut := ⟨17229,[(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f17229 : AnnotatedLeaf := [⟨⟨4043375700585594,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14741204205817695,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨53273014131524646,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t17229 : CornerProof.Search := .done
def c17230 : Cut := ⟨17230,[(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f17230 : AnnotatedLeaf := [⟨⟨2966059113313568,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7338750556673856,[0, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨61752784367940511,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t17230 : CornerProof.Search := .done
def c17245 : Cut := ⟨17245,[(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f17245 : AnnotatedLeaf := [⟨⟨33697462771168228,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14182096435368079,[0, 9, 2, 10, 1, 6, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24178034831391628,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t17245 : CornerProof.Search := .done
def c17264 : Cut := ⟨17264,[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(0,2719696793371278),(12916323731298582,13992684042240130),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f17264 : AnnotatedLeaf := [⟨⟨10115625195029418,[4, 0, 9, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23060856559558572,[4, 0, 9, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨38881112283339944,[4, 7, 0, 2, 1, 11, 6]⟩,(.rotate 3 .terminal)⟩]
def t17264 : CornerProof.Search := .done
def c17270 : Cut := ⟨17270,[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f17270 : AnnotatedLeaf := [⟨⟨7192825858296519,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39411096968352815,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25453671211278600,[0, 8, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t17270 : CornerProof.Search := .done
def c17271 : Cut := ⟨17271,[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f17271 : AnnotatedLeaf := [⟨⟨7192825858296519,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39411096968352815,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25453671211278600,[0, 8, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t17271 : CornerProof.Search := .done
def c17297 : Cut := ⟨17297,[(9432317002704587,10611356628042660),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,12463393474182201),(2719696793371278,5439393586742556),(5248081395147798,8610882487532388),(-2039772595028460,-1359848396685640),(0,4305441243766194)]⟩
def f17297 : AnnotatedLeaf := [⟨⟨20457183373285058,[0, 9, 8, 5, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9224130875377589,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42376279789265288,[0, 9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t17297 : CornerProof.Search := .done
def c17307 : Cut := ⟨17307,[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]⟩
def f17307 : AnnotatedLeaf := [⟨⟨4958300339572390,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7094069628630847,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨60005224069724698,[0, 9, 8, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t17307 : CornerProof.Search := .done
def c17312 : Cut := ⟨17312,[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(0,7074237752028440),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f17312 : AnnotatedLeaf := [⟨⟨30459939426510911,[9, 8, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1014513133863606,[0, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨40583141477553417,[0, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t17312 : CornerProof.Search := .done
def c17313 : Cut := ⟨17313,[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(0,7074237752028440),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f17313 : AnnotatedLeaf := [⟨⟨30459939426510911,[9, 8, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1014513133863606,[0, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨40583141477553417,[0, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t17313 : CornerProof.Search := .done
def c17317 : Cut := ⟨17317,[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f17317 : AnnotatedLeaf := [⟨⟨30459939426510911,[9, 8, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1014513133863606,[0, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨40583141477553417,[0, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t17317 : CornerProof.Search := .done
def c17323 : Cut := ⟨17323,[(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(3537118876014220,5305678314021330),(10878787173485113,16318180760227669),(-8610882487532389,-4727610113987785),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f17323 : AnnotatedLeaf := [⟨⟨2808255216155921,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19995617157638418,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨49253721664133596,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def t17323 : CornerProof.Search := .done
def c17353 : Cut := ⟨17353,[(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,4759469388399736),(-3229080932824647,-2152720621883098)]⟩
def f17353 : AnnotatedLeaf := [⟨⟨37661045062650359,[0, 9, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15766848580635498,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18629700394642077,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t17353 : CornerProof.Search := .done
def c17365 : Cut := ⟨17365,[(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,6856248367367467),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f17365 : AnnotatedLeaf := [⟨⟨3226762047390911,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨36516523527953295,[0, 8, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32314308462583729,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩]
def t17365 : CornerProof.Search := .done
def c17366 : Cut := ⟨17366,[(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,6856248367367467),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f17366 : AnnotatedLeaf := [⟨⟨3226762047390911,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨36516523527953295,[0, 8, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32314308462583729,[2, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩]
def t17366 : CornerProof.Search := .done
def c17370 : Cut := ⟨17370,[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,16606989038283566),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f17370 : AnnotatedLeaf := [⟨⟨8796530736062983,[0, 9, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22390258037021743,[0, 9, 2, 10, 1, 11, 6, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40870805264843209,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def t17370 : CornerProof.Search := .done
def cuts : List Cut := [c17221,c17226,c17229,c17230,c17245,c17264,c17270,c17271,c17297,c17307,c17312,c17313,c17317,c17323,c17353,c17365,c17366,c17370]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17221,t17221,c17221.box),(f17226,t17226,c17226.box),(f17229,t17229,c17229.box),(f17230,t17230,c17230.box),(f17245,t17245,c17245.box),(f17264,t17264,c17264.box),(f17270,t17270,c17270.box),(f17271,t17271,c17271.box),(f17297,t17297,c17297.box),(f17307,t17307,c17307.box),(f17312,t17312,c17312.box),(f17313,t17313,c17313.box),(f17317,t17317,c17317.box),(f17323,t17323,c17323.box),(f17353,t17353,c17353.box),(f17365,t17365,c17365.box),(f17366,t17366,c17366.box),(f17370,t17370,c17370.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17221 : FifthStrict.CornerKernel.rawCheck f17221 t17221 c17221.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17221 : StrictCut c17221 := physical c17221 f17221 t17221 check17221
theorem check17226 : FifthStrict.CornerKernel.rawCheck f17226 t17226 c17226.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17226 : StrictCut c17226 := physical c17226 f17226 t17226 check17226
theorem check17229 : FifthStrict.CornerKernel.rawCheck f17229 t17229 c17229.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17229 : StrictCut c17229 := physical c17229 f17229 t17229 check17229
theorem check17230 : FifthStrict.CornerKernel.rawCheck f17230 t17230 c17230.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17230 : StrictCut c17230 := physical c17230 f17230 t17230 check17230
theorem check17245 : FifthStrict.CornerKernel.rawCheck f17245 t17245 c17245.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17245 : StrictCut c17245 := physical c17245 f17245 t17245 check17245
theorem check17264 : FifthStrict.CornerKernel.rawCheck f17264 t17264 c17264.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17264 : StrictCut c17264 := physical c17264 f17264 t17264 check17264
theorem check17270 : FifthStrict.CornerKernel.rawCheck f17270 t17270 c17270.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17270 : StrictCut c17270 := physical c17270 f17270 t17270 check17270
theorem check17271 : FifthStrict.CornerKernel.rawCheck f17271 t17271 c17271.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17271 : StrictCut c17271 := physical c17271 f17271 t17271 check17271
theorem check17297 : FifthStrict.CornerKernel.rawCheck f17297 t17297 c17297.box = true := check_of_batch batchCheckOK 8 rfl
theorem area17297 : StrictCut c17297 := physical c17297 f17297 t17297 check17297
theorem check17307 : FifthStrict.CornerKernel.rawCheck f17307 t17307 c17307.box = true := check_of_batch batchCheckOK 9 rfl
theorem area17307 : StrictCut c17307 := physical c17307 f17307 t17307 check17307
theorem check17312 : FifthStrict.CornerKernel.rawCheck f17312 t17312 c17312.box = true := check_of_batch batchCheckOK 10 rfl
theorem area17312 : StrictCut c17312 := physical c17312 f17312 t17312 check17312
theorem check17313 : FifthStrict.CornerKernel.rawCheck f17313 t17313 c17313.box = true := check_of_batch batchCheckOK 11 rfl
theorem area17313 : StrictCut c17313 := physical c17313 f17313 t17313 check17313
theorem check17317 : FifthStrict.CornerKernel.rawCheck f17317 t17317 c17317.box = true := check_of_batch batchCheckOK 12 rfl
theorem area17317 : StrictCut c17317 := physical c17317 f17317 t17317 check17317
theorem check17323 : FifthStrict.CornerKernel.rawCheck f17323 t17323 c17323.box = true := check_of_batch batchCheckOK 13 rfl
theorem area17323 : StrictCut c17323 := physical c17323 f17323 t17323 check17323
theorem check17353 : FifthStrict.CornerKernel.rawCheck f17353 t17353 c17353.box = true := check_of_batch batchCheckOK 14 rfl
theorem area17353 : StrictCut c17353 := physical c17353 f17353 t17353 check17353
theorem check17365 : FifthStrict.CornerKernel.rawCheck f17365 t17365 c17365.box = true := check_of_batch batchCheckOK 15 rfl
theorem area17365 : StrictCut c17365 := physical c17365 f17365 t17365 check17365
theorem check17366 : FifthStrict.CornerKernel.rawCheck f17366 t17366 c17366.box = true := check_of_batch batchCheckOK 16 rfl
theorem area17366 : StrictCut c17366 := physical c17366 f17366 t17366 check17366
theorem check17370 : FifthStrict.CornerKernel.rawCheck f17370 t17370 c17370.box = true := check_of_batch batchCheckOK 17 rfl
theorem area17370 : StrictCut c17370 := physical c17370 f17370 t17370 check17370
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17221
  · exact area17226
  · exact area17229
  · exact area17230
  · exact area17245
  · exact area17264
  · exact area17270
  · exact area17271
  · exact area17297
  · exact area17307
  · exact area17312
  · exact area17313
  · exact area17317
  · exact area17323
  · exact area17353
  · exact area17365
  · exact area17366
  · exact area17370
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0291
