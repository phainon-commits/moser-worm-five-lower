import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0216
def c5621 : Cut := ⟨5621,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f5621 : AnnotatedLeaf := [⟨⟨6806035242328883,[12, 0, 9, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨15973668054896709,[12, 0, 9, 6, 2, 1, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨49277890740702343,[9, 6, 2, 7, 1, 8, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩]
def t5621 : CornerProof.Search := .done
def c5622 : Cut := ⟨5622,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f5622 : AnnotatedLeaf := [⟨⟨19237827668516830,[12, 9, 6, 2, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨16279553006186498,[9, 6, 2, 7, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨36540213363224606,[9, 6, 2, 7, 1, 8, 4, 12]⟩,.terminal⟩]
def t5622 : CornerProof.Search := .done
def c5635 : Cut := ⟨5635,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f5635 : AnnotatedLeaf := [⟨⟨40410339801003092,[9, 6, 2, 7, 1, 8, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨30100215306994618,[12, 0, 9, 6, 2, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨1547038929930224,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩]
def t5635 : CornerProof.Search := .done
def c5644 : Cut := ⟨5644,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5644 : AnnotatedLeaf := [⟨⟨20226240009372597,[6, 2, 1, 5, 0, 9]⟩,.terminal⟩,⟨⟨15615188169830337,[0, 9, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨36216165858725000,[0, 9, 6, 2, 1, 4]⟩,.terminal⟩]
def t5644 : CornerProof.Search := .done
def c5652 : Cut := ⟨5652,[(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5652 : AnnotatedLeaf := [⟨⟨3343348856643675,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2083714739010269,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨66630530442273991,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5652 : CornerProof.Search := .done
def c5654 : Cut := ⟨5654,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f5654 : AnnotatedLeaf := [⟨⟨4308975240717165,[12, 0, 9, 6, 2, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19578836197417067,[12, 0, 9, 6, 2, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨48169782599793703,[9, 6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t5654 : CornerProof.Search := .done
def c5656 : Cut := ⟨5656,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5656 : AnnotatedLeaf := [⟨⟨29531308784619755,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21121075711717559,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21405209541590621,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5656 : CornerProof.Search := .done
def c5657 : Cut := ⟨5657,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f5657 : AnnotatedLeaf := [⟨⟨29531308784619755,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨21121075711717559,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21405209541590621,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t5657 : CornerProof.Search := .done
def c5660 : Cut := ⟨5660,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f5660 : AnnotatedLeaf := [⟨⟨13858846500859498,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35340024418289268,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22858723118779168,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5660 : CornerProof.Search := .done
def c5661 : Cut := ⟨5661,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f5661 : AnnotatedLeaf := [⟨⟨13858846500859498,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35340024418289268,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22858723118779168,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t5661 : CornerProof.Search := .done
def c5676 : Cut := ⟨5676,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8400661662686138,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f5676 : AnnotatedLeaf := [⟨⟨3343348856643675,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2083714739010269,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨66630530442273991,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5676 : CornerProof.Search := .done
def c5696 : Cut := ⟨5696,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f5696 : AnnotatedLeaf := [⟨⟨7123859607100413,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨12010101704116529,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨52923632726710993,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t5696 : CornerProof.Search := .done
def c5697 : Cut := ⟨5697,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-7534522176590841,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f5697 : AnnotatedLeaf := [⟨⟨2427944028278154,[9, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨16028465581321678,[9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨53601184428328103,[9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t5697 : CornerProof.Search := .done
def c5711 : Cut := ⟨5711,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f5711 : AnnotatedLeaf := [⟨⟨334231151551990,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16745607024567862,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨54977755861808083,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5711 : CornerProof.Search := .done
def c5724 : Cut := ⟨5724,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11339165303521255),(-7835544937412105,-7534522176590841),(-13491867190429904,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,-555187909391546)]⟩
def f5724 : AnnotatedLeaf := [⟨⟨40377195685646249,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11701859997351762,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨19978538354929924,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩]
def t5724 : CornerProof.Search := .done
def c5726 : Cut := ⟨5726,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f5726 : AnnotatedLeaf := [⟨⟨278789966641614,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨7264802243425967,[0, 9, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨64514001827860354,[6, 2, 7, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t5726 : CornerProof.Search := .done
def c5727 : Cut := ⟨5727,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5727 : AnnotatedLeaf := [⟨⟨10374860387973802,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18421070097069025,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨43261663552885107,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t5727 : CornerProof.Search := .done
def c5766 : Cut := ⟨5766,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5766 : AnnotatedLeaf := [⟨⟨5008485566507560,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16095098071096114,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨50954010400324260,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5766 : CornerProof.Search := .done
def cuts : List Cut := [c5621,c5622,c5635,c5644,c5652,c5654,c5656,c5657,c5660,c5661,c5676,c5696,c5697,c5711,c5724,c5726,c5727,c5766]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5621,t5621,c5621.box),(f5622,t5622,c5622.box),(f5635,t5635,c5635.box),(f5644,t5644,c5644.box),(f5652,t5652,c5652.box),(f5654,t5654,c5654.box),(f5656,t5656,c5656.box),(f5657,t5657,c5657.box),(f5660,t5660,c5660.box),(f5661,t5661,c5661.box),(f5676,t5676,c5676.box),(f5696,t5696,c5696.box),(f5697,t5697,c5697.box),(f5711,t5711,c5711.box),(f5724,t5724,c5724.box),(f5726,t5726,c5726.box),(f5727,t5727,c5727.box),(f5766,t5766,c5766.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5621 : FifthStrict.CornerKernel.rawCheck f5621 t5621 c5621.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5621 : StrictCut c5621 := physical c5621 f5621 t5621 check5621
theorem check5622 : FifthStrict.CornerKernel.rawCheck f5622 t5622 c5622.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5622 : StrictCut c5622 := physical c5622 f5622 t5622 check5622
theorem check5635 : FifthStrict.CornerKernel.rawCheck f5635 t5635 c5635.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5635 : StrictCut c5635 := physical c5635 f5635 t5635 check5635
theorem check5644 : FifthStrict.CornerKernel.rawCheck f5644 t5644 c5644.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5644 : StrictCut c5644 := physical c5644 f5644 t5644 check5644
theorem check5652 : FifthStrict.CornerKernel.rawCheck f5652 t5652 c5652.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5652 : StrictCut c5652 := physical c5652 f5652 t5652 check5652
theorem check5654 : FifthStrict.CornerKernel.rawCheck f5654 t5654 c5654.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5654 : StrictCut c5654 := physical c5654 f5654 t5654 check5654
theorem check5656 : FifthStrict.CornerKernel.rawCheck f5656 t5656 c5656.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5656 : StrictCut c5656 := physical c5656 f5656 t5656 check5656
theorem check5657 : FifthStrict.CornerKernel.rawCheck f5657 t5657 c5657.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5657 : StrictCut c5657 := physical c5657 f5657 t5657 check5657
theorem check5660 : FifthStrict.CornerKernel.rawCheck f5660 t5660 c5660.box = true := check_of_batch batchCheckOK 8 rfl
theorem area5660 : StrictCut c5660 := physical c5660 f5660 t5660 check5660
theorem check5661 : FifthStrict.CornerKernel.rawCheck f5661 t5661 c5661.box = true := check_of_batch batchCheckOK 9 rfl
theorem area5661 : StrictCut c5661 := physical c5661 f5661 t5661 check5661
theorem check5676 : FifthStrict.CornerKernel.rawCheck f5676 t5676 c5676.box = true := check_of_batch batchCheckOK 10 rfl
theorem area5676 : StrictCut c5676 := physical c5676 f5676 t5676 check5676
theorem check5696 : FifthStrict.CornerKernel.rawCheck f5696 t5696 c5696.box = true := check_of_batch batchCheckOK 11 rfl
theorem area5696 : StrictCut c5696 := physical c5696 f5696 t5696 check5696
theorem check5697 : FifthStrict.CornerKernel.rawCheck f5697 t5697 c5697.box = true := check_of_batch batchCheckOK 12 rfl
theorem area5697 : StrictCut c5697 := physical c5697 f5697 t5697 check5697
theorem check5711 : FifthStrict.CornerKernel.rawCheck f5711 t5711 c5711.box = true := check_of_batch batchCheckOK 13 rfl
theorem area5711 : StrictCut c5711 := physical c5711 f5711 t5711 check5711
theorem check5724 : FifthStrict.CornerKernel.rawCheck f5724 t5724 c5724.box = true := check_of_batch batchCheckOK 14 rfl
theorem area5724 : StrictCut c5724 := physical c5724 f5724 t5724 check5724
theorem check5726 : FifthStrict.CornerKernel.rawCheck f5726 t5726 c5726.box = true := check_of_batch batchCheckOK 15 rfl
theorem area5726 : StrictCut c5726 := physical c5726 f5726 t5726 check5726
theorem check5727 : FifthStrict.CornerKernel.rawCheck f5727 t5727 c5727.box = true := check_of_batch batchCheckOK 16 rfl
theorem area5727 : StrictCut c5727 := physical c5727 f5727 t5727 check5727
theorem check5766 : FifthStrict.CornerKernel.rawCheck f5766 t5766 c5766.box = true := check_of_batch batchCheckOK 17 rfl
theorem area5766 : StrictCut c5766 := physical c5766 f5766 t5766 check5766
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5621
  · exact area5622
  · exact area5635
  · exact area5644
  · exact area5652
  · exact area5654
  · exact area5656
  · exact area5657
  · exact area5660
  · exact area5661
  · exact area5676
  · exact area5696
  · exact area5697
  · exact area5711
  · exact area5724
  · exact area5726
  · exact area5727
  · exact area5766
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0216
