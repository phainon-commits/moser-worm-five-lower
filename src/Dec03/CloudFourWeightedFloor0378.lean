import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0378
def c33222 : Cut := ⟨33222,[(58951981266903670,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33222 : AnnotatedLeaf := [⟨⟨2427449134294358,[0, 9, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46767905590438140,[0, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22862239313195437,[0, 9, 2, 7, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t33222 : CornerProof.Search := .done
def c33227 : Cut := ⟨33227,[(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4843621399236970),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33227 : AnnotatedLeaf := [⟨⟨10521361835333818,[0, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨52329282884054120,[0, 9, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9206949318539997,[0, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t33227 : CornerProof.Search := .done
def c33229 : Cut := ⟨33229,[(61310060517579817,66026219018932111),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f33229 : AnnotatedLeaf := [⟨⟨16066923151643742,[0, 9, 6, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12462387274401441,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43528283611882752,[7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t33229 : CornerProof.Search := .done
def c33236 : Cut := ⟨33236,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f33236 : AnnotatedLeaf := [⟨⟨11260454055365053,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38202467305449682,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22594672677113200,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t33236 : CornerProof.Search := .done
def c33238 : Cut := ⟨33238,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f33238 : AnnotatedLeaf := [⟨⟨22663257671579252,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44117504063237346,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5276832303111337,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33238 : CornerProof.Search := .done
def c33243 : Cut := ⟨33243,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(12238635570170752,12918559768513571),(-6458161865649292,-6189071787913905),(4759469388399736,5439393586742556),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f33243 : AnnotatedLeaf := [⟨⟨29891225442027317,[0, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨34159420547780870,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8006948048119747,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t33243 : CornerProof.Search := .done
def c33249 : Cut := ⟨33249,[(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]⟩
def f33249 : AnnotatedLeaf := [⟨⟨3379354955520517,[0, 6, 2, 7, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33533377829711077,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨35144861252696341,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33249 : CornerProof.Search := .done
def c33255 : Cut := ⟨33255,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(1359848396685639,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f33255 : AnnotatedLeaf := [⟨⟨14078608399674717,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25918610442902156,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨32060375195351061,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t33255 : CornerProof.Search := .done
def c33256 : Cut := ⟨33256,[(62489100142917890,63078619955586927),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(5439393586742556,5779355685913965),(-5112711476972357,-4843621399236970),(0,339962099171409),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-1614540466412324,-1076360310941549)]⟩
def f33256 : AnnotatedLeaf := [⟨⟨10521361835333818,[0, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨52329282884054120,[0, 9, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9206949318539997,[0, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t33256 : CornerProof.Search := .done
def c33262 : Cut := ⟨33262,[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4980084070825996),(10878787173485113,12238635570170752),(-11675697326108472,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f33262 : AnnotatedLeaf := [⟨⟨18722859334518072,[0, 7, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22483106552782622,[0, 2, 7, 10, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30851628150627240,[0, 9, 2, 7, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33262 : CornerProof.Search := .done
def c33288 : Cut := ⟨33288,[(66026219018932111,75458536021636699),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10258370568242614,-8610882487532389),(8839014578456653,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f33288 : AnnotatedLeaf := [⟨⟨12064481780961584,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13201127061478977,[0, 9, 6, 7, 8, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46791985195487374,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33288 : CornerProof.Search := .done
def c33299 : Cut := ⟨33299,[(4716158501352293,9432317002704587),(318340698841279812,332489174345336692),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-27196967933712784,-21757574346970227),(8610882487532388,12498382480119197),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]⟩
def f33299 : AnnotatedLeaf := [⟨⟨15283017304290096,[5, 6, 2, 1, 9, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19098371868447199,[5, 2, 12, 1, 8, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨37676204865190639,[2, 7, 1, 4, 10, 11]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t33299 : CornerProof.Search := .done
def c33300 : Cut := ⟨33300,[(7074237752028440,9432317002704587),(247598321320995409,254672559073023850),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,2152720621883097)]⟩
def f33300 : AnnotatedLeaf := [⟨⟨16833651388476638,[0, 9, 2, 10, 3, 11, 5, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16004984157124073,[0, 7, 8, 3, 11, 4]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨39218958492327224,[0, 2, 10, 3, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t33300 : CornerProof.Search := .done
def c33313 : Cut := ⟨33313,[(56593902016227524,58951981266903670),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-5439393586742557,0),(-7534522176590841,-6458161865649292),(-8159090380113836,0),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f33313 : AnnotatedLeaf := [⟨⟨34502155864523623,[2, 1, 5, 10, 0, 6]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨27450507045906062,[0, 2, 7, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10104931127498249,[0, 2, 7, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33313 : CornerProof.Search := .done
def c33316 : Cut := ⟨33316,[(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(198078657056796327,212227132560853208),(-21757574346970227,-20397725950284588),(2520215072052469,7094091029736277),(-21757574346970227,-16318180760227671),(2152720621883097,3229080932824645),(-21757574346970227,-10878787173485114),(259433999846334,8610882487532388)]⟩
def f33316 : AnnotatedLeaf := [⟨⟨36875950986354934,[11, 6, 2, 12, 1, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12625666023034109,[11, 6, 2, 7, 1, 3, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22555977028538892,[10, 0, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t33316 : CornerProof.Search := .done
def c33326 : Cut := ⟨33326,[(57772941641565597,58951981266903670),(311266461089251372,314803579965265592),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f33326 : AnnotatedLeaf := [⟨⟨34467849206412421,[11, 2, 1, 5, 10]⟩,.terminal⟩,⟨⟨10111290508513763,[2, 1, 5, 10, 0]⟩,.terminal⟩,⟨⟨27478454323001751,[0, 6, 7, 1, 4, 10]⟩,(.rotate 3 .terminal)⟩]
def t33326 : CornerProof.Search := .done
def c33329 : Cut := ⟨33329,[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f33329 : AnnotatedLeaf := [⟨⟨22783899859440571,[0, 2, 7, 1, 4, 10]⟩,.terminal⟩,⟨⟨27515316699332369,[0, 6, 2, 1, 4, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨21758377479154995,[0, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33329 : CornerProof.Search := .done
def c33335 : Cut := ⟨33335,[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-2152720621883098,0)]⟩
def f33335 : AnnotatedLeaf := [⟨⟨17565711309298642,[2, 7, 1, 3, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨22755710830077356,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31736171898551937,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩]
def t33335 : CornerProof.Search := .done
def cuts : List Cut := [c33222,c33227,c33229,c33236,c33238,c33243,c33249,c33255,c33256,c33262,c33288,c33299,c33300,c33313,c33316,c33326,c33329,c33335]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33222,t33222,c33222.box),(f33227,t33227,c33227.box),(f33229,t33229,c33229.box),(f33236,t33236,c33236.box),(f33238,t33238,c33238.box),(f33243,t33243,c33243.box),(f33249,t33249,c33249.box),(f33255,t33255,c33255.box),(f33256,t33256,c33256.box),(f33262,t33262,c33262.box),(f33288,t33288,c33288.box),(f33299,t33299,c33299.box),(f33300,t33300,c33300.box),(f33313,t33313,c33313.box),(f33316,t33316,c33316.box),(f33326,t33326,c33326.box),(f33329,t33329,c33329.box),(f33335,t33335,c33335.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33222 : FifthStrict.CornerKernel.rawCheck f33222 t33222 c33222.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33222 : StrictCut c33222 := physical c33222 f33222 t33222 check33222
theorem check33227 : FifthStrict.CornerKernel.rawCheck f33227 t33227 c33227.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33227 : StrictCut c33227 := physical c33227 f33227 t33227 check33227
theorem check33229 : FifthStrict.CornerKernel.rawCheck f33229 t33229 c33229.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33229 : StrictCut c33229 := physical c33229 f33229 t33229 check33229
theorem check33236 : FifthStrict.CornerKernel.rawCheck f33236 t33236 c33236.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33236 : StrictCut c33236 := physical c33236 f33236 t33236 check33236
theorem check33238 : FifthStrict.CornerKernel.rawCheck f33238 t33238 c33238.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33238 : StrictCut c33238 := physical c33238 f33238 t33238 check33238
theorem check33243 : FifthStrict.CornerKernel.rawCheck f33243 t33243 c33243.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33243 : StrictCut c33243 := physical c33243 f33243 t33243 check33243
theorem check33249 : FifthStrict.CornerKernel.rawCheck f33249 t33249 c33249.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33249 : StrictCut c33249 := physical c33249 f33249 t33249 check33249
theorem check33255 : FifthStrict.CornerKernel.rawCheck f33255 t33255 c33255.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33255 : StrictCut c33255 := physical c33255 f33255 t33255 check33255
theorem check33256 : FifthStrict.CornerKernel.rawCheck f33256 t33256 c33256.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33256 : StrictCut c33256 := physical c33256 f33256 t33256 check33256
theorem check33262 : FifthStrict.CornerKernel.rawCheck f33262 t33262 c33262.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33262 : StrictCut c33262 := physical c33262 f33262 t33262 check33262
theorem check33288 : FifthStrict.CornerKernel.rawCheck f33288 t33288 c33288.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33288 : StrictCut c33288 := physical c33288 f33288 t33288 check33288
theorem check33299 : FifthStrict.CornerKernel.rawCheck f33299 t33299 c33299.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33299 : StrictCut c33299 := physical c33299 f33299 t33299 check33299
theorem check33300 : FifthStrict.CornerKernel.rawCheck f33300 t33300 c33300.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33300 : StrictCut c33300 := physical c33300 f33300 t33300 check33300
theorem check33313 : FifthStrict.CornerKernel.rawCheck f33313 t33313 c33313.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33313 : StrictCut c33313 := physical c33313 f33313 t33313 check33313
theorem check33316 : FifthStrict.CornerKernel.rawCheck f33316 t33316 c33316.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33316 : StrictCut c33316 := physical c33316 f33316 t33316 check33316
theorem check33326 : FifthStrict.CornerKernel.rawCheck f33326 t33326 c33326.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33326 : StrictCut c33326 := physical c33326 f33326 t33326 check33326
theorem check33329 : FifthStrict.CornerKernel.rawCheck f33329 t33329 c33329.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33329 : StrictCut c33329 := physical c33329 f33329 t33329 check33329
theorem check33335 : FifthStrict.CornerKernel.rawCheck f33335 t33335 c33335.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33335 : StrictCut c33335 := physical c33335 f33335 t33335 check33335
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33222
  · exact area33227
  · exact area33229
  · exact area33236
  · exact area33238
  · exact area33243
  · exact area33249
  · exact area33255
  · exact area33256
  · exact area33262
  · exact area33288
  · exact area33299
  · exact area33300
  · exact area33313
  · exact area33316
  · exact area33326
  · exact area33329
  · exact area33335
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0378
