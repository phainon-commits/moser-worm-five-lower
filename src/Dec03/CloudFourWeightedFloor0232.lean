import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0232
def c7647 : Cut := ⟨7647,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f7647 : AnnotatedLeaf := [⟨⟨16685254682278237,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11281183295787508,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44091156059862189,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t7647 : CornerProof.Search := .done
def c7650 : Cut := ⟨7650,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f7650 : AnnotatedLeaf := [⟨⟨22101931153649683,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15964966956310142,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨33990695927968109,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7650 : CornerProof.Search := .done
def c7654 : Cut := ⟨7654,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f7654 : AnnotatedLeaf := [⟨⟨624524320448226,[2, 7, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9850088565486417,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨61582981151993292,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩]
def t7654 : CornerProof.Search := .done
def c7662 : Cut := ⟨7662,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10496716192617808,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f7662 : AnnotatedLeaf := [⟨⟨29095919464658350,[0, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨4985666161448998,[12, 0, 6, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨37976008411820586,[0, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩]
def t7662 : CornerProof.Search := .done
def c7668 : Cut := ⟨7668,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f7668 : AnnotatedLeaf := [⟨⟨15979434623948450,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37370303479346425,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18707855934633059,[0, 6, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩]
def t7668 : CornerProof.Search := .done
def c7674 : Cut := ⟨7674,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f7674 : AnnotatedLeaf := [⟨⟨23788399268090620,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨18351241839226685,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29917952930610630,[0, 6, 2, 7, 10, 1, 5]⟩,.terminal⟩]
def t7674 : CornerProof.Search := .done
def c7677 : Cut := ⟨7677,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7677 : AnnotatedLeaf := [⟨⟨5845222100479354,[9, 6, 2, 7, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15147675113005341,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨51064696824443239,[9, 6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t7677 : CornerProof.Search := .done
def c7680 : Cut := ⟨7680,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f7680 : AnnotatedLeaf := [⟨⟨23788399268090620,[0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨18351241839226685,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨29917952930610630,[0, 6, 2, 7, 10, 1, 5]⟩,.terminal⟩]
def t7680 : CornerProof.Search := .done
def c7681 : Cut := ⟨7681,[(69563337894946331,70152857707615368),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f7681 : AnnotatedLeaf := [⟨⟨12944774722610961,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨16550034267060389,[6, 2, 10, 1, 5, 12, 0, 9]⟩,.terminal⟩,⟨⟨42562785048256585,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩]
def t7681 : CornerProof.Search := .done
def c7682 : Cut := ⟨7682,[(70152857707615368,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f7682 : AnnotatedLeaf := [⟨⟨12944774722610961,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨16550034267060389,[6, 2, 10, 1, 5, 12, 0, 9]⟩,.terminal⟩,⟨⟨42562785048256585,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩]
def t7682 : CornerProof.Search := .done
def c7694 : Cut := ⟨7694,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7694 : AnnotatedLeaf := [⟨⟨41338651588040631,[0, 6, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12542500894990422,[0, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18176441554896882,[9, 6, 2, 1, 3, 8, 5, 12]⟩,(.rotate 2 .terminal)⟩]
def t7694 : CornerProof.Search := .done
def c7703 : Cut := ⟨7703,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f7703 : AnnotatedLeaf := [⟨⟨22014303232678783,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17260422865459808,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32782867939789344,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7703 : CornerProof.Search := .done
def c7705 : Cut := ⟨7705,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f7705 : AnnotatedLeaf := [⟨⟨22014303232678783,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨17260422865459808,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32782867939789344,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7705 : CornerProof.Search := .done
def c7707 : Cut := ⟨7707,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f7707 : AnnotatedLeaf := [⟨⟨22014303232678783,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17260422865459808,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32782867939789344,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7707 : CornerProof.Search := .done
def c7725 : Cut := ⟨7725,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f7725 : AnnotatedLeaf := [⟨⟨14605322534609394,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24877829793995933,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨32574441709322607,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t7725 : CornerProof.Search := .done
def c7726 : Cut := ⟨7726,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f7726 : AnnotatedLeaf := [⟨⟨14605322534609394,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24877829793995933,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨32574441709322607,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t7726 : CornerProof.Search := .done
def c7728 : Cut := ⟨7728,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f7728 : AnnotatedLeaf := [⟨⟨7631058383841798,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9023278546562585,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨55403257107523552,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7728 : CornerProof.Search := .done
def c7730 : Cut := ⟨7730,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f7730 : AnnotatedLeaf := [⟨⟨7631058383841798,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9023278546562585,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨55403257107523552,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7730 : CornerProof.Search := .done
def cuts : List Cut := [c7647,c7650,c7654,c7662,c7668,c7674,c7677,c7680,c7681,c7682,c7694,c7703,c7705,c7707,c7725,c7726,c7728,c7730]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7647,t7647,c7647.box),(f7650,t7650,c7650.box),(f7654,t7654,c7654.box),(f7662,t7662,c7662.box),(f7668,t7668,c7668.box),(f7674,t7674,c7674.box),(f7677,t7677,c7677.box),(f7680,t7680,c7680.box),(f7681,t7681,c7681.box),(f7682,t7682,c7682.box),(f7694,t7694,c7694.box),(f7703,t7703,c7703.box),(f7705,t7705,c7705.box),(f7707,t7707,c7707.box),(f7725,t7725,c7725.box),(f7726,t7726,c7726.box),(f7728,t7728,c7728.box),(f7730,t7730,c7730.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7647 : FifthStrict.CornerKernel.rawCheck f7647 t7647 c7647.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7647 : StrictCut c7647 := physical c7647 f7647 t7647 check7647
theorem check7650 : FifthStrict.CornerKernel.rawCheck f7650 t7650 c7650.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7650 : StrictCut c7650 := physical c7650 f7650 t7650 check7650
theorem check7654 : FifthStrict.CornerKernel.rawCheck f7654 t7654 c7654.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7654 : StrictCut c7654 := physical c7654 f7654 t7654 check7654
theorem check7662 : FifthStrict.CornerKernel.rawCheck f7662 t7662 c7662.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7662 : StrictCut c7662 := physical c7662 f7662 t7662 check7662
theorem check7668 : FifthStrict.CornerKernel.rawCheck f7668 t7668 c7668.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7668 : StrictCut c7668 := physical c7668 f7668 t7668 check7668
theorem check7674 : FifthStrict.CornerKernel.rawCheck f7674 t7674 c7674.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7674 : StrictCut c7674 := physical c7674 f7674 t7674 check7674
theorem check7677 : FifthStrict.CornerKernel.rawCheck f7677 t7677 c7677.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7677 : StrictCut c7677 := physical c7677 f7677 t7677 check7677
theorem check7680 : FifthStrict.CornerKernel.rawCheck f7680 t7680 c7680.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7680 : StrictCut c7680 := physical c7680 f7680 t7680 check7680
theorem check7681 : FifthStrict.CornerKernel.rawCheck f7681 t7681 c7681.box = true := check_of_batch batchCheckOK 8 rfl
theorem area7681 : StrictCut c7681 := physical c7681 f7681 t7681 check7681
theorem check7682 : FifthStrict.CornerKernel.rawCheck f7682 t7682 c7682.box = true := check_of_batch batchCheckOK 9 rfl
theorem area7682 : StrictCut c7682 := physical c7682 f7682 t7682 check7682
theorem check7694 : FifthStrict.CornerKernel.rawCheck f7694 t7694 c7694.box = true := check_of_batch batchCheckOK 10 rfl
theorem area7694 : StrictCut c7694 := physical c7694 f7694 t7694 check7694
theorem check7703 : FifthStrict.CornerKernel.rawCheck f7703 t7703 c7703.box = true := check_of_batch batchCheckOK 11 rfl
theorem area7703 : StrictCut c7703 := physical c7703 f7703 t7703 check7703
theorem check7705 : FifthStrict.CornerKernel.rawCheck f7705 t7705 c7705.box = true := check_of_batch batchCheckOK 12 rfl
theorem area7705 : StrictCut c7705 := physical c7705 f7705 t7705 check7705
theorem check7707 : FifthStrict.CornerKernel.rawCheck f7707 t7707 c7707.box = true := check_of_batch batchCheckOK 13 rfl
theorem area7707 : StrictCut c7707 := physical c7707 f7707 t7707 check7707
theorem check7725 : FifthStrict.CornerKernel.rawCheck f7725 t7725 c7725.box = true := check_of_batch batchCheckOK 14 rfl
theorem area7725 : StrictCut c7725 := physical c7725 f7725 t7725 check7725
theorem check7726 : FifthStrict.CornerKernel.rawCheck f7726 t7726 c7726.box = true := check_of_batch batchCheckOK 15 rfl
theorem area7726 : StrictCut c7726 := physical c7726 f7726 t7726 check7726
theorem check7728 : FifthStrict.CornerKernel.rawCheck f7728 t7728 c7728.box = true := check_of_batch batchCheckOK 16 rfl
theorem area7728 : StrictCut c7728 := physical c7728 f7728 t7728 check7728
theorem check7730 : FifthStrict.CornerKernel.rawCheck f7730 t7730 c7730.box = true := check_of_batch batchCheckOK 17 rfl
theorem area7730 : StrictCut c7730 := physical c7730 f7730 t7730 check7730
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7647
  · exact area7650
  · exact area7654
  · exact area7662
  · exact area7668
  · exact area7674
  · exact area7677
  · exact area7680
  · exact area7681
  · exact area7682
  · exact area7694
  · exact area7703
  · exact area7705
  · exact area7707
  · exact area7725
  · exact area7726
  · exact area7728
  · exact area7730
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0232
