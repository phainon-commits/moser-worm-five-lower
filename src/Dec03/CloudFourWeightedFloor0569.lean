import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0569
def c32160 : Cut := ⟨32160,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-3229080932824647),(0,2719696793371278),(0,4305441243766194)]⟩
def f32160 : AnnotatedLeaf := [⟨⟨43117747791289702,[0, 5, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17181707671317641,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4978908239985393,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6779230335335197,[0, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t32160 : CornerProof.Search := .done
def c32161 : Cut := ⟨32161,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-7534522176590841,-6996342021120067),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f32161 : AnnotatedLeaf := [⟨⟨37223569430072855,[0, 5, 1, 3, 4]⟩,.terminal⟩,⟨⟨1313823950365718,[0, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32597645551639513,[5, 1, 3, 7, 0, 2]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨922555105849848,[0, 5, 1, 11, 7]⟩,.terminal⟩]
def t32161 : CornerProof.Search := .done
def c32166 : Cut := ⟨32166,[(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-6553964598650537),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f32166 : AnnotatedLeaf := [⟨⟨8243314610674690,[2, 1, 11, 7, 4, 0]⟩,.terminal⟩,⟨⟨16736008448638851,[4, 0, 2, 10, 1, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨8953039397967798,[4, 8, 0, 5, 6, 10, 1, 11]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨38125231580646594,[5, 6, 10, 1, 11, 7, 4, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32166 : CornerProof.Search := .done
def c32172 : Cut := ⟨32172,[(58951981266903670,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f32172 : AnnotatedLeaf := [⟨⟨24393491097183789,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12871949885128441,[2, 5, 10, 1, 7, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19438507203422011,[2, 10, 1, 3, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15353645852193693,[2, 10, 1, 3, 4, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t32172 : CornerProof.Search := .done
def c32174 : Cut := ⟨32174,[(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f32174 : AnnotatedLeaf := [⟨⟨26164402328765639,[0, 9, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13476918540839440,[0, 9, 2, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4276169283063997,[0, 9, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28140103885258858,[0, 8, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32174 : CornerProof.Search := .done
def c32178 : Cut := ⟨32178,[(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f32178 : AnnotatedLeaf := [⟨⟨17204028303726745,[5, 1, 3, 4, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨12866583179634318,[0, 9, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8509349815220189,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33477632739346682,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t32178 : CornerProof.Search := .done
def c32184 : Cut := ⟨32184,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2690900777353873)]⟩
def f32184 : AnnotatedLeaf := [⟨⟨6401287455193501,[0, 8, 5, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨275686662239183,[0, 5, 10, 3, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19992167472381446,[0, 9, 8, 5, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨45388452448113805,[0, 9, 2, 10, 3, 1, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t32184 : CornerProof.Search := .done
def c32185 : Cut := ⟨32185,[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-16251605307944148,-12916323731298583),(-16318180760227671,-10878787173485114),(-15161758697702461,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]⟩
def f32185 : AnnotatedLeaf := [⟨⟨6524757710231926,[0, 5, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11912097251329454,[0, 5, 2, 6, 1, 11, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23609155186499340,[0, 2, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30011583889867214,[0, 5, 2, 10, 1, 7, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t32185 : CornerProof.Search := .done
def c32187 : Cut := ⟨32187,[(61899580330248853,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3739583090885507,3909564140471212),(-2690900777353873,-2152720621883098)]⟩
def f32187 : AnnotatedLeaf := [⟨⟨7855221552645632,[0, 9, 2, 10, 1, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨1706855105752120,[0, 9, 8, 2, 10, 1, 11, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨35495908161242678,[0, 2, 10, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26999609218287504,[0, 9, 8, 5, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32187 : CornerProof.Search := .done
def c32190 : Cut := ⟨32190,[(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-151749690164174)]⟩
def f32190 : AnnotatedLeaf := [⟨⟨4972403807193060,[0, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16263363433703111,[0, 5, 10, 1, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26288501142072759,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24533325654959005,[0, 9, 5, 10, 1, 11, 7, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32190 : CornerProof.Search := .done
def c32194 : Cut := ⟨32194,[(63668139768255964,64847179393594037),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7803612254326228,-7534522176590841),(6799241983428195,7479166181771014),(-10225422953944712,-10090877915077019),(2719696793371278,4079545190056917),(-3166888023410511,-2152720621883098)]⟩
def f32194 : AnnotatedLeaf := [⟨⟨14893251421787651,[0, 9, 2, 10, 3, 1, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11074149938613525,[0, 9, 5, 10, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29659349076387253,[0, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16430843601139504,[0, 9, 5, 3, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t32194 : CornerProof.Search := .done
def c32196 : Cut := ⟨32196,[(63668139768255964,66026219018932111),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-1076360310941549)]⟩
def f32196 : AnnotatedLeaf := [⟨⟨14893251421787651,[0, 9, 2, 10, 3, 1, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11074149938613525,[0, 9, 5, 10, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29659349076387253,[0, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16430843601139504,[0, 9, 5, 3, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t32196 : CornerProof.Search := .done
def c32198 : Cut := ⟨32198,[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-2152720621883098,0)]⟩
def f32198 : AnnotatedLeaf := [⟨⟨24945202610669876,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22733365004101178,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22168293459503679,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2210732963653201,[0, 9, 8, 2, 10, 11, 7]⟩,(.rotate 4 .terminal)⟩]
def t32198 : CornerProof.Search := .done
def c32200 : Cut := ⟨32200,[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f32200 : AnnotatedLeaf := [⟨⟨38713305822036822,[0, 9, 5, 10, 11, 7, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8749871939463822,[0, 2, 5, 10, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23149234789449761,[0, 9, 2, 5, 3, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1445181486977529,[0, 5, 3, 7, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t32200 : CornerProof.Search := .done
def c32201 : Cut := ⟨32201,[(66026219018932111,68384298269608258),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(6799241983428195,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f32201 : AnnotatedLeaf := [⟨⟨8702030804361942,[5, 10, 1, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20065441254491546,[0, 9, 2, 10, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19830524130440676,[0, 9, 8, 5, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23459597848633770,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t32201 : CornerProof.Search := .done
def c32203 : Cut := ⟨32203,[(66026219018932111,75458536021636699),(84890853024341283,86659412462348393),(0,3537118876014220),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32203 : AnnotatedLeaf := [⟨⟨10061951737077932,[2, 10, 11, 1, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨861872524468620,[0, 9, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28137086025382551,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32996683750998831,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t32203 : CornerProof.Search := .done
def c32207 : Cut := ⟨32207,[(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-11301783264886261),(3399620991714097,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f32207 : AnnotatedLeaf := [⟨⟨8702030804361942,[5, 10, 1, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20065441254491546,[0, 9, 2, 10, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19830524130440676,[0, 9, 8, 5, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23459597848633770,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t32207 : CornerProof.Search := .done
def c32213 : Cut := ⟨32213,[(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(3537118876014220,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9845701050643042),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f32213 : AnnotatedLeaf := [⟨⟨22703792685002764,[0, 2, 10, 11, 7]⟩,.terminal⟩,⟨⟨323705915287358,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34633350800333859,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14396744637303953,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t32213 : CornerProof.Search := .done
def cuts : List Cut := [c32160,c32161,c32166,c32172,c32174,c32178,c32184,c32185,c32187,c32190,c32194,c32196,c32198,c32200,c32201,c32203,c32207,c32213]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32160,t32160,c32160.box),(f32161,t32161,c32161.box),(f32166,t32166,c32166.box),(f32172,t32172,c32172.box),(f32174,t32174,c32174.box),(f32178,t32178,c32178.box),(f32184,t32184,c32184.box),(f32185,t32185,c32185.box),(f32187,t32187,c32187.box),(f32190,t32190,c32190.box),(f32194,t32194,c32194.box),(f32196,t32196,c32196.box),(f32198,t32198,c32198.box),(f32200,t32200,c32200.box),(f32201,t32201,c32201.box),(f32203,t32203,c32203.box),(f32207,t32207,c32207.box),(f32213,t32213,c32213.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32160 : FifthStrict.CornerKernel.rawCheck f32160 t32160 c32160.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32160 : StrictCut c32160 := physical c32160 f32160 t32160 check32160
theorem check32161 : FifthStrict.CornerKernel.rawCheck f32161 t32161 c32161.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32161 : StrictCut c32161 := physical c32161 f32161 t32161 check32161
theorem check32166 : FifthStrict.CornerKernel.rawCheck f32166 t32166 c32166.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32166 : StrictCut c32166 := physical c32166 f32166 t32166 check32166
theorem check32172 : FifthStrict.CornerKernel.rawCheck f32172 t32172 c32172.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32172 : StrictCut c32172 := physical c32172 f32172 t32172 check32172
theorem check32174 : FifthStrict.CornerKernel.rawCheck f32174 t32174 c32174.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32174 : StrictCut c32174 := physical c32174 f32174 t32174 check32174
theorem check32178 : FifthStrict.CornerKernel.rawCheck f32178 t32178 c32178.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32178 : StrictCut c32178 := physical c32178 f32178 t32178 check32178
theorem check32184 : FifthStrict.CornerKernel.rawCheck f32184 t32184 c32184.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32184 : StrictCut c32184 := physical c32184 f32184 t32184 check32184
theorem check32185 : FifthStrict.CornerKernel.rawCheck f32185 t32185 c32185.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32185 : StrictCut c32185 := physical c32185 f32185 t32185 check32185
theorem check32187 : FifthStrict.CornerKernel.rawCheck f32187 t32187 c32187.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32187 : StrictCut c32187 := physical c32187 f32187 t32187 check32187
theorem check32190 : FifthStrict.CornerKernel.rawCheck f32190 t32190 c32190.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32190 : StrictCut c32190 := physical c32190 f32190 t32190 check32190
theorem check32194 : FifthStrict.CornerKernel.rawCheck f32194 t32194 c32194.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32194 : StrictCut c32194 := physical c32194 f32194 t32194 check32194
theorem check32196 : FifthStrict.CornerKernel.rawCheck f32196 t32196 c32196.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32196 : StrictCut c32196 := physical c32196 f32196 t32196 check32196
theorem check32198 : FifthStrict.CornerKernel.rawCheck f32198 t32198 c32198.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32198 : StrictCut c32198 := physical c32198 f32198 t32198 check32198
theorem check32200 : FifthStrict.CornerKernel.rawCheck f32200 t32200 c32200.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32200 : StrictCut c32200 := physical c32200 f32200 t32200 check32200
theorem check32201 : FifthStrict.CornerKernel.rawCheck f32201 t32201 c32201.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32201 : StrictCut c32201 := physical c32201 f32201 t32201 check32201
theorem check32203 : FifthStrict.CornerKernel.rawCheck f32203 t32203 c32203.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32203 : StrictCut c32203 := physical c32203 f32203 t32203 check32203
theorem check32207 : FifthStrict.CornerKernel.rawCheck f32207 t32207 c32207.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32207 : StrictCut c32207 := physical c32207 f32207 t32207 check32207
theorem check32213 : FifthStrict.CornerKernel.rawCheck f32213 t32213 c32213.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32213 : StrictCut c32213 := physical c32213 f32213 t32213 check32213
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32160
  · exact area32161
  · exact area32166
  · exact area32172
  · exact area32174
  · exact area32178
  · exact area32184
  · exact area32185
  · exact area32187
  · exact area32190
  · exact area32194
  · exact area32196
  · exact area32198
  · exact area32200
  · exact area32201
  · exact area32203
  · exact area32207
  · exact area32213
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0569
