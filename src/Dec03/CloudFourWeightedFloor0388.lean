import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0388
def c34168 : Cut := ⟨34168,[(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f34168 : AnnotatedLeaf := [⟨⟨6342887435013852,[4, 7, 12, 0, 9, 10, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨536594959922938,[4, 7, 0, 9, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨65178111642991144,[4, 7, 12, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t34168 : CornerProof.Search := .done
def c34172 : Cut := ⟨34172,[(0,1179039625338073),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-1019886297514230,-679924198342820),(9149062643003162,9687242798473936),(2719696793371278,3059658892542687),(10763603109415485,11301783264886259),(-1359848396685640,0),(2152720621883097,3229080932824645)]⟩
def f34172 : AnnotatedLeaf := [⟨⟨4461815950603692,[0, 9, 2, 8, 10, 1, 11, 6, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨43968713346114745,[4, 0, 9, 2, 8, 3, 1, 11, 6]⟩,.terminal⟩,⟨⟨23627064741209497,[4, 12, 0, 9, 2, 8, 3, 10, 1, 6]⟩,(.rotate 9 .terminal)⟩]
def t34172 : CornerProof.Search := .done
def c34175 : Cut := ⟨34175,[(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,11495636347046215),(-10878787173485114,-9518938776799475),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f34175 : AnnotatedLeaf := [⟨⟨10879028422309952,[0, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21998370001600304,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨39180195614017679,[4, 7, 12, 9, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t34175 : CornerProof.Search := .done
def c34178 : Cut := ⟨34178,[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(10763603109415485,11822707067736832),(-21757574346970227,-16318180760227671),(8866297835359227,12916323731298582),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194)]⟩
def f34178 : AnnotatedLeaf := [⟨⟨5628449583010393,[9, 8, 5, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15370293158675441,[4, 12, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨51058851296242100,[9, 8, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t34178 : CornerProof.Search := .done
def c34181 : Cut := ⟨34181,[(0,4716158501352293),(123799160660497704,127336279536511924),(6632097892526662,7074237752028440),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-8499052479285246,-8159090380113836),(1614540466412322,2152720621883097)]⟩
def f34181 : AnnotatedLeaf := [⟨⟨18891430293549648,[2, 3, 10, 1, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19761055998102095,[2, 10, 1, 6, 4, 7, 12, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨33405107746276191,[9, 2, 8, 5, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t34181 : CornerProof.Search := .done
def c34183 : Cut := ⟨34183,[(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f34183 : AnnotatedLeaf := [⟨⟨9922852117695987,[9, 8, 10, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨25571449878708202,[9, 8, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨36563292041523746,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t34183 : CornerProof.Search := .done
def c34184 : Cut := ⟨34184,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f34184 : AnnotatedLeaf := [⟨⟨15630519647941005,[4, 7, 0, 9, 8, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25479615980357520,[4, 7, 0, 9, 8, 5, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30947458409629409,[4, 0, 9, 8, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t34184 : CornerProof.Search := .done
def c34189 : Cut := ⟨34189,[(1179039625338073,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10225422953944710,10494513031680097),(-4759469388399738,-4419507289228328),(11369755193342237,12634227618127320),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f34189 : AnnotatedLeaf := [⟨⟨37813339326296932,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29123100107371189,[0, 9, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5121154604259813,[0, 9, 5, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t34189 : CornerProof.Search := .done
def c34190 : Cut := ⟨34190,[(2358079250676146,2947599063345182),(122030601222490594,123799160660497704),(8842797190035550,10611356628042660),(-12918559768513574,-12238635570170754),(9014517604135468,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,10898148148283178),(-5439393586742557,-4079545190056918),(2152720621883097,3214882704495413)]⟩
def f34190 : AnnotatedLeaf := [⟨⟨6342887435013852,[4, 7, 12, 0, 9, 10, 1, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨536594959922938,[4, 7, 0, 9, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨65178111642991144,[4, 7, 12, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t34190 : CornerProof.Search := .done
def c34191 : Cut := ⟨34191,[(2358079250676146,2947599063345182),(122030601222490594,123799160660497704),(8842797190035550,10611356628042660),(-12238635570170754,-11558711371827934),(9014517604135468,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,10898148148283178),(-5439393586742557,-4124231526855553),(2152720621883097,2950585537627458)]⟩
def f34191 : AnnotatedLeaf := [⟨⟨6342887435013852,[4, 7, 12, 0, 9, 10, 1, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨536594959922938,[4, 7, 0, 9, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨65178111642991144,[4, 7, 12, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t34191 : CornerProof.Search := .done
def c34192 : Cut := ⟨34192,[(2358079250676146,2947599063345182),(123357020800995926,123799160660497704),(8842797190035550,10611356628042660),(-14278408165199213,-13598483966856393),(9418152720738549,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f34192 : AnnotatedLeaf := [⟨⟨6342887435013852,[4, 7, 12, 0, 9, 10, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨536594959922938,[4, 7, 0, 9, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨65178111642991144,[4, 7, 12, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t34192 : CornerProof.Search := .done
def c34204 : Cut := ⟨34204,[(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19122868078391802,-19037877553598949),(8879972565267775,9149062643003162),(-13598483966856393,-12918559768513574),(9687242798473936,10763603109415485),(-6799241983428197,-6119317785085377),(2152720621883097,3229080932824645)]⟩
def f34204 : AnnotatedLeaf := [⟨⟨28004912149600893,[9, 2, 8, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14013484921924544,[9, 2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨30039196966402497,[9, 2, 8, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t34204 : CornerProof.Search := .done
def c34208 : Cut := ⟨34208,[(4716158501352293,9432317002704587),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-6119317785085377,-5439393586742557),(0,2152720621883097)]⟩
def f34208 : AnnotatedLeaf := [⟨⟨28004912149600893,[9, 2, 8, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨14013484921924544,[9, 2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 2 7 true (.side 11 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨30039196966402497,[9, 2, 8, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩]
def t34208 : CornerProof.Search := .done
def c34211 : Cut := ⟨34211,[(7074237752028440,8253277377366513),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(-679924198342820,0),(6458161865649291,8610882487532388),(0,679924198342819),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f34211 : AnnotatedLeaf := [⟨⟨18164387616451029,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨32820798841118127,[0, 9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21072407580358778,[4, 7, 0, 9, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t34211 : CornerProof.Search := .done
def c34212 : Cut := ⟨34212,[(9432317002704587,10021836815373623),(123799160660497704,127336279536511924),(7074237752028440,7958517471031995),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-9518938776799475),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(3229080932824645,3498171010560032)]⟩
def f34212 : AnnotatedLeaf := [⟨⟨2575537578105465,[4, 12, 0, 2, 8, 5, 10, 1, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨36325316900733802,[4, 12, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨33156739559088667,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t34212 : CornerProof.Search := .done
def c34215 : Cut := ⟨34215,[(9432317002704587,10021836815373623),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291),(-5779355685913967,-5439393586742557),(2152720621883097,2421810699618484)]⟩
def f34215 : AnnotatedLeaf := [⟨⟨24140276940346129,[4, 7, 12, 0, 9, 2, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨13256764229844009,[4, 7, 12, 0, 9, 2, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨34660552867737796,[4, 7, 12, 0, 9, 8, 5, 1, 11]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩]
def t34215 : CornerProof.Search := .done
def c34220 : Cut := ⟨34220,[(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f34220 : AnnotatedLeaf := [⟨⟨2575537578105465,[4, 12, 0, 2, 8, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨36325316900733802,[4, 12, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨33156739559088667,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t34220 : CornerProof.Search := .done
def c34225 : Cut := ⟨34225,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f34225 : AnnotatedLeaf := [⟨⟨25902885674443229,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28414714755759159,[9, 2, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨17739993607725547,[4, 12, 9, 8, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t34225 : CornerProof.Search := .done
def cuts : List Cut := [c34168,c34172,c34175,c34178,c34181,c34183,c34184,c34189,c34190,c34191,c34192,c34204,c34208,c34211,c34212,c34215,c34220,c34225]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34168,t34168,c34168.box),(f34172,t34172,c34172.box),(f34175,t34175,c34175.box),(f34178,t34178,c34178.box),(f34181,t34181,c34181.box),(f34183,t34183,c34183.box),(f34184,t34184,c34184.box),(f34189,t34189,c34189.box),(f34190,t34190,c34190.box),(f34191,t34191,c34191.box),(f34192,t34192,c34192.box),(f34204,t34204,c34204.box),(f34208,t34208,c34208.box),(f34211,t34211,c34211.box),(f34212,t34212,c34212.box),(f34215,t34215,c34215.box),(f34220,t34220,c34220.box),(f34225,t34225,c34225.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34168 : FifthStrict.CornerKernel.rawCheck f34168 t34168 c34168.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34168 : StrictCut c34168 := physical c34168 f34168 t34168 check34168
theorem check34172 : FifthStrict.CornerKernel.rawCheck f34172 t34172 c34172.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34172 : StrictCut c34172 := physical c34172 f34172 t34172 check34172
theorem check34175 : FifthStrict.CornerKernel.rawCheck f34175 t34175 c34175.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34175 : StrictCut c34175 := physical c34175 f34175 t34175 check34175
theorem check34178 : FifthStrict.CornerKernel.rawCheck f34178 t34178 c34178.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34178 : StrictCut c34178 := physical c34178 f34178 t34178 check34178
theorem check34181 : FifthStrict.CornerKernel.rawCheck f34181 t34181 c34181.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34181 : StrictCut c34181 := physical c34181 f34181 t34181 check34181
theorem check34183 : FifthStrict.CornerKernel.rawCheck f34183 t34183 c34183.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34183 : StrictCut c34183 := physical c34183 f34183 t34183 check34183
theorem check34184 : FifthStrict.CornerKernel.rawCheck f34184 t34184 c34184.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34184 : StrictCut c34184 := physical c34184 f34184 t34184 check34184
theorem check34189 : FifthStrict.CornerKernel.rawCheck f34189 t34189 c34189.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34189 : StrictCut c34189 := physical c34189 f34189 t34189 check34189
theorem check34190 : FifthStrict.CornerKernel.rawCheck f34190 t34190 c34190.box = true := check_of_batch batchCheckOK 8 rfl
theorem area34190 : StrictCut c34190 := physical c34190 f34190 t34190 check34190
theorem check34191 : FifthStrict.CornerKernel.rawCheck f34191 t34191 c34191.box = true := check_of_batch batchCheckOK 9 rfl
theorem area34191 : StrictCut c34191 := physical c34191 f34191 t34191 check34191
theorem check34192 : FifthStrict.CornerKernel.rawCheck f34192 t34192 c34192.box = true := check_of_batch batchCheckOK 10 rfl
theorem area34192 : StrictCut c34192 := physical c34192 f34192 t34192 check34192
theorem check34204 : FifthStrict.CornerKernel.rawCheck f34204 t34204 c34204.box = true := check_of_batch batchCheckOK 11 rfl
theorem area34204 : StrictCut c34204 := physical c34204 f34204 t34204 check34204
theorem check34208 : FifthStrict.CornerKernel.rawCheck f34208 t34208 c34208.box = true := check_of_batch batchCheckOK 12 rfl
theorem area34208 : StrictCut c34208 := physical c34208 f34208 t34208 check34208
theorem check34211 : FifthStrict.CornerKernel.rawCheck f34211 t34211 c34211.box = true := check_of_batch batchCheckOK 13 rfl
theorem area34211 : StrictCut c34211 := physical c34211 f34211 t34211 check34211
theorem check34212 : FifthStrict.CornerKernel.rawCheck f34212 t34212 c34212.box = true := check_of_batch batchCheckOK 14 rfl
theorem area34212 : StrictCut c34212 := physical c34212 f34212 t34212 check34212
theorem check34215 : FifthStrict.CornerKernel.rawCheck f34215 t34215 c34215.box = true := check_of_batch batchCheckOK 15 rfl
theorem area34215 : StrictCut c34215 := physical c34215 f34215 t34215 check34215
theorem check34220 : FifthStrict.CornerKernel.rawCheck f34220 t34220 c34220.box = true := check_of_batch batchCheckOK 16 rfl
theorem area34220 : StrictCut c34220 := physical c34220 f34220 t34220 check34220
theorem check34225 : FifthStrict.CornerKernel.rawCheck f34225 t34225 c34225.box = true := check_of_batch batchCheckOK 17 rfl
theorem area34225 : StrictCut c34225 := physical c34225 f34225 t34225 check34225
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34168
  · exact area34172
  · exact area34175
  · exact area34178
  · exact area34181
  · exact area34183
  · exact area34184
  · exact area34189
  · exact area34190
  · exact area34191
  · exact area34192
  · exact area34204
  · exact area34208
  · exact area34211
  · exact area34212
  · exact area34215
  · exact area34220
  · exact area34225
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0388
