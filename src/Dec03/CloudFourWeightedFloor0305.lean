import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0305
def c19112 : Cut := ⟨19112,[(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19112 : AnnotatedLeaf := [⟨⟨8766183896506692,[0, 2, 5, 1, 11, 4, 7, 12]⟩,.terminal⟩,⟨⟨142914780616778,[0, 2, 5, 1, 4, 7, 12]⟩,.terminal⟩,⟨⟨63148495360804465,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t19112 : CornerProof.Search := .done
def c19114 : Cut := ⟨19114,[(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f19114 : AnnotatedLeaf := [⟨⟨26795057767824579,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14481317828395990,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30781218441707366,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t19114 : CornerProof.Search := .done
def c19116 : Cut := ⟨19116,[(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f19116 : AnnotatedLeaf := [⟨⟨18831690801097316,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10280075900833906,[0, 9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨42945827335996713,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t19116 : CornerProof.Search := .done
def c19118 : Cut := ⟨19118,[(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f19118 : AnnotatedLeaf := [⟨⟨18831690801097316,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10280075900833906,[0, 9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨42945827335996713,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t19118 : CornerProof.Search := .done
def c19127 : Cut := ⟨19127,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19127 : AnnotatedLeaf := [⟨⟨28092758183005965,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11310283611024537,[8, 1, 11, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32654552243897432,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t19127 : CornerProof.Search := .done
def c19128 : Cut := ⟨19128,[(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(0,679924198342819),(4305441243766194,6458161865649291),(-4419507289228328,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19128 : AnnotatedLeaf := [⟨⟨31446669241783720,[0, 2, 1, 11, 6, 4, 7, 12]⟩,.terminal⟩,⟨⟨24580736045547180,[0, 8, 3, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨16030188750597035,[0, 8, 1, 11, 4, 7, 12]⟩,.terminal⟩]
def t19128 : CornerProof.Search := .done
def c19148 : Cut := ⟨19148,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f19148 : AnnotatedLeaf := [⟨⟨4384940153482824,[4, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨21875195254755028,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨45797458629690082,[0, 9, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t19148 : CornerProof.Search := .done
def c19150 : Cut := ⟨19150,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f19150 : AnnotatedLeaf := [⟨⟨46309603583801418,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12083765606040750,[0, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13664224848085766,[0, 8, 10, 1, 4]⟩,.terminal⟩]
def t19150 : CornerProof.Search := .done
def c19154 : Cut := ⟨19154,[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-10763603109415486,-10225422953944712),(-10878787173485114,-5439393586742557),(-12916323731298583,-9121332719089546),(0,2719696793371278),(-4305441243766195,0)]⟩
def f19154 : AnnotatedLeaf := [⟨⟨46309603583801418,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12083765606040750,[0, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13664224848085766,[0, 8, 10, 1, 4]⟩,.terminal⟩]
def t19154 : CornerProof.Search := .done
def c19155 : Cut := ⟨19155,[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-10225422953944712,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-8761848191073430),(0,2719696793371278),(-4305441243766195,0)]⟩
def f19155 : AnnotatedLeaf := [⟨⟨46309603583801418,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12083765606040750,[0, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13664224848085766,[0, 8, 10, 1, 4]⟩,.terminal⟩]
def t19155 : CornerProof.Search := .done
def c19156 : Cut := ⟨19156,[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-9687242798473938,-9149062643003164),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f19156 : AnnotatedLeaf := [⟨⟨46309603583801418,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12083765606040750,[0, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13664224848085766,[0, 8, 10, 1, 4]⟩,.terminal⟩]
def t19156 : CornerProof.Search := .done
def c19157 : Cut := ⟨19157,[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-9149062643003164,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f19157 : AnnotatedLeaf := [⟨⟨46309603583801418,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12083765606040750,[0, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13664224848085766,[0, 8, 10, 1, 4]⟩,.terminal⟩]
def t19157 : CornerProof.Search := .done
def c19171 : Cut := ⟨19171,[(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]⟩
def f19171 : AnnotatedLeaf := [⟨⟨22485872650130829,[12, 0, 8, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9968403397870208,[12, 0, 8, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨39603317989926897,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t19171 : CornerProof.Search := .done
def c19196 : Cut := ⟨19196,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f19196 : AnnotatedLeaf := [⟨⟨45237726336072939,[0, 9, 2, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18904213382789571,[0, 9, 7, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7915654319065424,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19196 : CornerProof.Search := .done
def c19220 : Cut := ⟨19220,[(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19220 : AnnotatedLeaf := [⟨⟨40128158299582894,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3493984392288835,[0, 2, 8, 10, 11, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨28435451346056206,[0, 7, 8, 10, 11, 3, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t19220 : CornerProof.Search := .done
def c19222 : Cut := ⟨19222,[(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19222 : AnnotatedLeaf := [⟨⟨14433310609289725,[0, 9, 2, 8, 10, 11, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨29484303670473775,[0, 9, 2, 8, 1, 3, 6]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨28139979758164434,[0, 7, 2, 8, 10, 1, 3, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t19222 : CornerProof.Search := .done
def c19225 : Cut := ⟨19225,[(0,4716158501352293),(113187804032455044,141484755040568805),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(4305441243766194,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f19225 : AnnotatedLeaf := [⟨⟨9741701117801635,[4, 11, 2, 3, 12, 1, 9]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨56242111769463606,[4, 11, 2, 12, 1, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨6073781150662694,[4, 11, 2, 12, 1]⟩,.terminal⟩]
def t19225 : CornerProof.Search := .done
def c19234 : Cut := ⟨19234,[(56593902016227524,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(10878787173485113,19037877553598947),(-8175375036078437,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f19234 : AnnotatedLeaf := [⟨⟨14141279555340483,[0, 9, 7, 8, 10, 1, 11, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨27217667126118524,[0, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨30698647356468928,[0, 9, 8, 10, 1, 11, 6]⟩,(.rotate 6 .terminal)⟩]
def t19234 : CornerProof.Search := .done
def cuts : List Cut := [c19112,c19114,c19116,c19118,c19127,c19128,c19148,c19150,c19154,c19155,c19156,c19157,c19171,c19196,c19220,c19222,c19225,c19234]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19112,t19112,c19112.box),(f19114,t19114,c19114.box),(f19116,t19116,c19116.box),(f19118,t19118,c19118.box),(f19127,t19127,c19127.box),(f19128,t19128,c19128.box),(f19148,t19148,c19148.box),(f19150,t19150,c19150.box),(f19154,t19154,c19154.box),(f19155,t19155,c19155.box),(f19156,t19156,c19156.box),(f19157,t19157,c19157.box),(f19171,t19171,c19171.box),(f19196,t19196,c19196.box),(f19220,t19220,c19220.box),(f19222,t19222,c19222.box),(f19225,t19225,c19225.box),(f19234,t19234,c19234.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19112 : FifthStrict.CornerKernel.rawCheck f19112 t19112 c19112.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19112 : StrictCut c19112 := physical c19112 f19112 t19112 check19112
theorem check19114 : FifthStrict.CornerKernel.rawCheck f19114 t19114 c19114.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19114 : StrictCut c19114 := physical c19114 f19114 t19114 check19114
theorem check19116 : FifthStrict.CornerKernel.rawCheck f19116 t19116 c19116.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19116 : StrictCut c19116 := physical c19116 f19116 t19116 check19116
theorem check19118 : FifthStrict.CornerKernel.rawCheck f19118 t19118 c19118.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19118 : StrictCut c19118 := physical c19118 f19118 t19118 check19118
theorem check19127 : FifthStrict.CornerKernel.rawCheck f19127 t19127 c19127.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19127 : StrictCut c19127 := physical c19127 f19127 t19127 check19127
theorem check19128 : FifthStrict.CornerKernel.rawCheck f19128 t19128 c19128.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19128 : StrictCut c19128 := physical c19128 f19128 t19128 check19128
theorem check19148 : FifthStrict.CornerKernel.rawCheck f19148 t19148 c19148.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19148 : StrictCut c19148 := physical c19148 f19148 t19148 check19148
theorem check19150 : FifthStrict.CornerKernel.rawCheck f19150 t19150 c19150.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19150 : StrictCut c19150 := physical c19150 f19150 t19150 check19150
theorem check19154 : FifthStrict.CornerKernel.rawCheck f19154 t19154 c19154.box = true := check_of_batch batchCheckOK 8 rfl
theorem area19154 : StrictCut c19154 := physical c19154 f19154 t19154 check19154
theorem check19155 : FifthStrict.CornerKernel.rawCheck f19155 t19155 c19155.box = true := check_of_batch batchCheckOK 9 rfl
theorem area19155 : StrictCut c19155 := physical c19155 f19155 t19155 check19155
theorem check19156 : FifthStrict.CornerKernel.rawCheck f19156 t19156 c19156.box = true := check_of_batch batchCheckOK 10 rfl
theorem area19156 : StrictCut c19156 := physical c19156 f19156 t19156 check19156
theorem check19157 : FifthStrict.CornerKernel.rawCheck f19157 t19157 c19157.box = true := check_of_batch batchCheckOK 11 rfl
theorem area19157 : StrictCut c19157 := physical c19157 f19157 t19157 check19157
theorem check19171 : FifthStrict.CornerKernel.rawCheck f19171 t19171 c19171.box = true := check_of_batch batchCheckOK 12 rfl
theorem area19171 : StrictCut c19171 := physical c19171 f19171 t19171 check19171
theorem check19196 : FifthStrict.CornerKernel.rawCheck f19196 t19196 c19196.box = true := check_of_batch batchCheckOK 13 rfl
theorem area19196 : StrictCut c19196 := physical c19196 f19196 t19196 check19196
theorem check19220 : FifthStrict.CornerKernel.rawCheck f19220 t19220 c19220.box = true := check_of_batch batchCheckOK 14 rfl
theorem area19220 : StrictCut c19220 := physical c19220 f19220 t19220 check19220
theorem check19222 : FifthStrict.CornerKernel.rawCheck f19222 t19222 c19222.box = true := check_of_batch batchCheckOK 15 rfl
theorem area19222 : StrictCut c19222 := physical c19222 f19222 t19222 check19222
theorem check19225 : FifthStrict.CornerKernel.rawCheck f19225 t19225 c19225.box = true := check_of_batch batchCheckOK 16 rfl
theorem area19225 : StrictCut c19225 := physical c19225 f19225 t19225 check19225
theorem check19234 : FifthStrict.CornerKernel.rawCheck f19234 t19234 c19234.box = true := check_of_batch batchCheckOK 17 rfl
theorem area19234 : StrictCut c19234 := physical c19234 f19234 t19234 check19234
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19112
  · exact area19114
  · exact area19116
  · exact area19118
  · exact area19127
  · exact area19128
  · exact area19148
  · exact area19150
  · exact area19154
  · exact area19155
  · exact area19156
  · exact area19157
  · exact area19171
  · exact area19196
  · exact area19220
  · exact area19222
  · exact area19225
  · exact area19234
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0305
