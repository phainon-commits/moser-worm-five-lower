import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0275
def c13024 : Cut := ⟨13024,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8283477279806017,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f13024 : AnnotatedLeaf := [⟨⟨37534580958694846,[2, 10, 1, 11, 8, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨13258653075556525,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨21264360003676564,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩]
def t13024 : CornerProof.Search := .done
def c13029 : Cut := ⟨13029,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8545366281881224,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f13029 : AnnotatedLeaf := [⟨⟨19550120054142491,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2907568664288721,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨49599905319496722,[0, 6, 2, 10, 1, 11, 8, 4]⟩,.terminal⟩]
def t13029 : CornerProof.Search := .done
def c13039 : Cut := ⟨13039,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f13039 : AnnotatedLeaf := [⟨⟨4065828414542248,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36823652016947770,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨31168113606437916,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t13039 : CornerProof.Search := .done
def c13046 : Cut := ⟨13046,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f13046 : AnnotatedLeaf := [⟨⟨4065828414542248,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36823652016947770,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨31168113606437916,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t13046 : CornerProof.Search := .done
def c13064 : Cut := ⟨13064,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f13064 : AnnotatedLeaf := [⟨⟨11483349450714606,[6, 2, 10, 1, 3, 12, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨24795715553903695,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨35778529033309633,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13064 : CornerProof.Search := .done
def c13075 : Cut := ⟨13075,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f13075 : AnnotatedLeaf := [⟨⟨421356132618437,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨17931118305460618,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨53705119599848879,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t13075 : CornerProof.Search := .done
def c13077 : Cut := ⟨13077,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f13077 : AnnotatedLeaf := [⟨⟨8536857937350007,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨15674132002329303,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨47846604098248625,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13077 : CornerProof.Search := .done
def c13079 : Cut := ⟨13079,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f13079 : AnnotatedLeaf := [⟨⟨421356132618437,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨17931118305460618,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨53705119599848879,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t13079 : CornerProof.Search := .done
def c13163 : Cut := ⟨13163,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,9956332876209323),(-12238635570170754,-10878787173485114),(10494513031680097,10763603109415485),(-5439393586742557,-4079545190056918),(2390160482301234,4305441243766194)]⟩
def f13163 : AnnotatedLeaf := [⟨⟨23938655300718521,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨38851280760844932,[4, 7, 12, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9267657976364481,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t13163 : CornerProof.Search := .done
def c13164 : Cut := ⟨13164,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,9956332876209323),(-12238635570170754,-10878787173485114),(10494513031680097,10763603109415485),(-4079545190056918,-2719696793371279),(2326677021377880,4305441243766194)]⟩
def f13164 : AnnotatedLeaf := [⟨⟨23938655300718521,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨38851280760844932,[4, 7, 12, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9267657976364481,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t13164 : CornerProof.Search := .done
def c13171 : Cut := ⟨13171,[(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(4305441243766194,6050366323710446)]⟩
def f13171 : AnnotatedLeaf := [⟨⟨23938655300718521,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨38851280760844932,[4, 7, 12, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9267657976364481,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t13171 : CornerProof.Search := .done
def c13172 : Cut := ⟨13172,[(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f13172 : AnnotatedLeaf := [⟨⟨15528883981288692,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨24816049101261239,[4, 7, 12, 0, 2, 8, 5, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨31712660955378003,[4, 7, 0, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t13172 : CornerProof.Search := .done
def c13174 : Cut := ⟨13174,[(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f13174 : AnnotatedLeaf := [⟨⟨23938655300718521,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨38851280760844932,[4, 7, 12, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9267657976364481,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t13174 : CornerProof.Search := .done
def c13176 : Cut := ⟨13176,[(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f13176 : AnnotatedLeaf := [⟨⟨23938655300718521,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩,⟨⟨38851280760844932,[4, 7, 12, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9267657976364481,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t13176 : CornerProof.Search := .done
def c13187 : Cut := ⟨13187,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-11558711371827934,-10878787173485114),(6501921001356644,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def f13187 : AnnotatedLeaf := [⟨⟨34108261601568980,[4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨11767135602696434,[4, 7, 12, 0, 9, 8, 5, 1, 11]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨26182196833662520,[4, 7, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩]
def t13187 : CornerProof.Search := .done
def c13194 : Cut := ⟨13194,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]⟩
def f13194 : AnnotatedLeaf := [⟨⟨26761377111622529,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4292694831841637,[2, 1, 11, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨41003522094463769,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t13194 : CornerProof.Search := .done
def c13199 : Cut := ⟨13199,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]⟩
def f13199 : AnnotatedLeaf := [⟨⟨26761377111622529,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4292694831841637,[2, 1, 11, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨41003522094463769,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t13199 : CornerProof.Search := .done
def c13214 : Cut := ⟨13214,[(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,3537118876014220),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f13214 : AnnotatedLeaf := [⟨⟨23763807284493768,[0, 8, 5, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨24447094068476766,[0, 2, 10, 1, 3, 7, 12]⟩,.terminal⟩,⟨⟨23846692684957400,[0, 9, 2, 1, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t13214 : CornerProof.Search := .done
def cuts : List Cut := [c13024,c13029,c13039,c13046,c13064,c13075,c13077,c13079,c13163,c13164,c13171,c13172,c13174,c13176,c13187,c13194,c13199,c13214]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13024,t13024,c13024.box),(f13029,t13029,c13029.box),(f13039,t13039,c13039.box),(f13046,t13046,c13046.box),(f13064,t13064,c13064.box),(f13075,t13075,c13075.box),(f13077,t13077,c13077.box),(f13079,t13079,c13079.box),(f13163,t13163,c13163.box),(f13164,t13164,c13164.box),(f13171,t13171,c13171.box),(f13172,t13172,c13172.box),(f13174,t13174,c13174.box),(f13176,t13176,c13176.box),(f13187,t13187,c13187.box),(f13194,t13194,c13194.box),(f13199,t13199,c13199.box),(f13214,t13214,c13214.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13024 : FifthStrict.CornerKernel.rawCheck f13024 t13024 c13024.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13024 : StrictCut c13024 := physical c13024 f13024 t13024 check13024
theorem check13029 : FifthStrict.CornerKernel.rawCheck f13029 t13029 c13029.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13029 : StrictCut c13029 := physical c13029 f13029 t13029 check13029
theorem check13039 : FifthStrict.CornerKernel.rawCheck f13039 t13039 c13039.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13039 : StrictCut c13039 := physical c13039 f13039 t13039 check13039
theorem check13046 : FifthStrict.CornerKernel.rawCheck f13046 t13046 c13046.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13046 : StrictCut c13046 := physical c13046 f13046 t13046 check13046
theorem check13064 : FifthStrict.CornerKernel.rawCheck f13064 t13064 c13064.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13064 : StrictCut c13064 := physical c13064 f13064 t13064 check13064
theorem check13075 : FifthStrict.CornerKernel.rawCheck f13075 t13075 c13075.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13075 : StrictCut c13075 := physical c13075 f13075 t13075 check13075
theorem check13077 : FifthStrict.CornerKernel.rawCheck f13077 t13077 c13077.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13077 : StrictCut c13077 := physical c13077 f13077 t13077 check13077
theorem check13079 : FifthStrict.CornerKernel.rawCheck f13079 t13079 c13079.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13079 : StrictCut c13079 := physical c13079 f13079 t13079 check13079
theorem check13163 : FifthStrict.CornerKernel.rawCheck f13163 t13163 c13163.box = true := check_of_batch batchCheckOK 8 rfl
theorem area13163 : StrictCut c13163 := physical c13163 f13163 t13163 check13163
theorem check13164 : FifthStrict.CornerKernel.rawCheck f13164 t13164 c13164.box = true := check_of_batch batchCheckOK 9 rfl
theorem area13164 : StrictCut c13164 := physical c13164 f13164 t13164 check13164
theorem check13171 : FifthStrict.CornerKernel.rawCheck f13171 t13171 c13171.box = true := check_of_batch batchCheckOK 10 rfl
theorem area13171 : StrictCut c13171 := physical c13171 f13171 t13171 check13171
theorem check13172 : FifthStrict.CornerKernel.rawCheck f13172 t13172 c13172.box = true := check_of_batch batchCheckOK 11 rfl
theorem area13172 : StrictCut c13172 := physical c13172 f13172 t13172 check13172
theorem check13174 : FifthStrict.CornerKernel.rawCheck f13174 t13174 c13174.box = true := check_of_batch batchCheckOK 12 rfl
theorem area13174 : StrictCut c13174 := physical c13174 f13174 t13174 check13174
theorem check13176 : FifthStrict.CornerKernel.rawCheck f13176 t13176 c13176.box = true := check_of_batch batchCheckOK 13 rfl
theorem area13176 : StrictCut c13176 := physical c13176 f13176 t13176 check13176
theorem check13187 : FifthStrict.CornerKernel.rawCheck f13187 t13187 c13187.box = true := check_of_batch batchCheckOK 14 rfl
theorem area13187 : StrictCut c13187 := physical c13187 f13187 t13187 check13187
theorem check13194 : FifthStrict.CornerKernel.rawCheck f13194 t13194 c13194.box = true := check_of_batch batchCheckOK 15 rfl
theorem area13194 : StrictCut c13194 := physical c13194 f13194 t13194 check13194
theorem check13199 : FifthStrict.CornerKernel.rawCheck f13199 t13199 c13199.box = true := check_of_batch batchCheckOK 16 rfl
theorem area13199 : StrictCut c13199 := physical c13199 f13199 t13199 check13199
theorem check13214 : FifthStrict.CornerKernel.rawCheck f13214 t13214 c13214.box = true := check_of_batch batchCheckOK 17 rfl
theorem area13214 : StrictCut c13214 := physical c13214 f13214 t13214 check13214
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13024
  · exact area13029
  · exact area13039
  · exact area13046
  · exact area13064
  · exact area13075
  · exact area13077
  · exact area13079
  · exact area13163
  · exact area13164
  · exact area13171
  · exact area13172
  · exact area13174
  · exact area13176
  · exact area13187
  · exact area13194
  · exact area13199
  · exact area13214
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0275
